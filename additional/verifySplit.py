"""Build the Lean appendix in a dedicated directory and replay each new module.
All paths are resolved before starting any child process. The optional resume
checks source, object and log digests. The main dependencies are external.
"""
import json,sys,os,re,time,shutil,hashlib,subprocess
from datetime import datetime,timezone
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED

def require(test,reason):
    if not test:raise RuntimeError(reason)
def sha(f):return hashlib.sha256(Path(f).read_bytes()).hexdigest()
def now():return datetime.now(timezone.utc).isoformat(timespec='seconds')
def stamp(v):print(now(),v,flush=True)
def write(p,x):
    t=p.with_suffix('.tmp')
    t.write_text(json.dumps(x,indent=2,sort_keys=True)+'\n');t.replace(p)
def files(root,ext):return sorted(root.glob('*.'+ext))

def run(root,core,jobs,mode):
    root,core=root.resolve(),core.resolve()
    src={f.stem:f for f in files(root,'lean')}
    deps={}
    outside={}
    def scan(u,folder):
        content=(folder/(u+'.lean')).read_text(encoding='utf-8')
        require(not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|ofReduceBool|implemented_by)\b',content),'prohibited term '+u)
        return re.findall(r'^import\s+(\w+)\s*$',content,re.M)
    def chase(n):
        if n in outside:return
        outside[n]=(sha(core/(n+'.lean')),sha(core/(n+'.olean')))
        for m in scan(n,core):
            if (core/(m+'.lean')).is_file():chase(m)
    for n in src:
        deps[n]=set()
        for m in scan(n,root):
            if m in src:deps[n].add(m)
            else:chase(m)
    require(not(set(outside)&set(src)),'module collision')
    lean=shutil.which('lean');checker=shutil.which('leanchecker')
    require(lean and checker,'Lean 4 and leanchecker required')
    env=dict(os.environ);env.update(LEAN_PATH=os.pathsep.join([str(root),str(core),env.get('LEAN_PATH','')]),LEAN_NUM_THREADS='2')
    state=root/'status.json'
    dig={'source':{n:sha(p)for n,p in src.items()},'dependencies':{n:list(a)for n,a in outside.items()},
         'lean':sha(Path(lean).resolve()),'checker':sha(Path(checker).resolve())}
    active=root/'active';active.mkdir()
    def entry(n,t):
        log=root/(n+'.log')
        oled=root/(n+'.olean')
        require(sha(src[n])==dig['source'][n],'source changed '+n)
        v=log.read_text()
        require(not re.search('error:|warning:|sorryAx|ofReduce',v),'problem in '+n)
        require(oled.stat().st_size>0,'empty module '+n)
        return {'seconds':t,'log':sha(log),'olean':sha(oled)}
    def replay_entry(n,t):
        p=root/(n+'.replay')
        require(p.read_text().strip()=='replaying '+n,'kernel replay did not select '+n)
        return {'seconds':t,'log':sha(p)}
    try:
        if state.exists():
            require(mode=='resume','directory already in use')
            data=json.loads(state.read_text())
            require(data['inputs']==dig,'inputs changed')
            done,again=data['done'],data['replay']
            for n,e in done.items():require(entry(n,e['seconds'])==e,'object or log changed '+n)
            for n,e in again.items():require(replay_entry(n,e['seconds'])==e,'replay changed '+n)
        else:
            done={};again={}
            if mode=='grid':
                for n in src:
                    if n.startswith('Grid'):done[n]=entry(n,None)
            else:require(not files(root,'olean'),'clean directory required')
            data={'start':now(),'inputs':dig,'done':done,'replay':again}
        require(set(again)<=set(done) and all(deps[n]<=set(done) for n in done),'invalid checkpoint')
        def call(n,r):
            t=time.monotonic()
            args=[checker,'-v',n]if r else [lean,'-t0','-j2','-s65536','-o',n+'.olean',n+'.lean']
            with (root/(n+('.replay'if r else'.log'))).open('wb')as f:
                p=subprocess.run(args,cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT)
            require(p.returncode==0,'failed '+n+' '+str(r)+' code '+str(p.returncode))
            sec=round(time.monotonic()-t,2)
            result=(replay_entry if r else entry)(n,sec)
            return result
        def priority(n):
            num=int(re.sub('[^0-9]','',n) or '0')
            phase=0 if n.startswith('Grid')else 1 if 'Ledger' in n else 3 if 'Walk' in n else 2
            return phase,num,n
        pending={}
        def snap(status):
            data.update(time=now(),status=status,running=[list(p)for p in pending.values()])
            write(state,data)
        with ThreadPoolExecutor(max_workers=max(4,jobs))as pool:
            problems=[]
            while len(again)<len(src):
                if (root/"workers").exists():jobs=max(1,min(4,int((root/"workers").read_text())))
                busy={n for n,_ in pending.values()}
                candidates=[n for n in src if n not in done and n not in busy and deps[n]<=set(done)]
                entry_points=sorted(candidates,key=priority)
                replays=sorted((n for n in done if n not in busy and n not in again),key=priority)
                for n,r in [(x,False)for x in entry_points]+[(x,True)for x in replays]:
                    if len(pending)>=jobs or problems:break
                    stamp(('REPLAY 'if r else'BUILD ')+n)
                    pending[pool.submit(call,n,r)]=(n,r)
                if problems and not pending:
                    snap('failed')
                    raise RuntimeError(problems)
                require(pending,'dependency cycle')
                snap('running')
                for f in wait(pending,return_when=FIRST_COMPLETED).done:
                    n,r=pending.pop(f)
                    try:res=f.result()
                    except Exception as e:
                        problems.append(str(e));stamp(str(e));continue
                    (again if r else done)[n]=res
                    stamp(f'OK {n} {res["seconds"]} compiled {len(done)}/{len(src)} replayed {len(again)}/{len(src)}')
                snap('running')
        for n,e in done.items():require(entry(n,e['seconds'])==e,'object or log changed '+n)
        for n,e in again.items():require(replay_entry(n,e['seconds'])==e,'replay changed '+n)
        for n,h in outside.items():
            require((sha(core/(n+'.lean')),sha(core/(n+'.olean')))==h,'dependency changed '+n)
        snap('passed')
        stamp('all passed')
    finally:active.rmdir()

if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
