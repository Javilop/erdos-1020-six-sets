#!/usr/bin/env python3
"""Check or reproduce the Lean extension with the pinned base project."""
from pathlib import Path
from datetime import datetime
from hashlib import sha256, file_digest
import argparse
import json
import re
import shutil
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
CORE = PROJECT / 'formal'
ALLOWED = {'propext','Classical.choice','Quot.sound'}
NFILES = 796

def require(test, why):
    if not test:
        raise RuntimeError(why)
def digest(p):
    with p.open('rb') as f:
        return file_digest(f,'sha256').hexdigest()
def read(p):
    return json.loads(p.read_bytes())
def validhash(s):
    return re.fullmatch('[a-f0-9]{64}',s) is not None

def sources(folder=HERE, core=CORE):
    names={f.stem:f for f in folder.glob('*.lean')}
    base={f.stem:f for f in core.glob('*.lean')}
    require(len(names)==NFILES and not (set(base)&set(names)), 'module count or collision')
    require({'Conclusion','PresentResult','AbsentResult','GridStart','MargenTestigo',
             'BalanceSiete','Avance32','Bandas','CuentasTotales','Todas','Remate31','LinkHighResult','LinkLowResult','SixGridStart'}<=names.keys(),'missing theorems')
    deps={}
    requests={}
    forbidden=re.compile(r'\b(sorry|sorryAx|admit|axiom|unsafe|partial|opaque|native_decide|ofReduceBool|ofReduceNat|implemented_by|extern|elab|macro|initialize|run_tac|run_elab|syntax|attribute|proof_wanted|allowUnsafe|skipKernelTC)\b')
    for n,p in names.items():
        content=p.read_text(encoding='utf-8')
        require(not forbidden.search(content) and not re.search(r'^#(?!print axioms )',content,re.M),'review '+n)
        options=re.findall(r'\bset_option\s+([\w.]+)',content)
        require(set(options)<={'Elab.async','exponentiation.threshold','maxHeartbeats','maxRecDepth'},
                'unexpected Lean option '+n)
        imports=re.findall(r'^import[ \t]+(.*)$',content,re.M)
        require(imports and all(m in names or m in base for m in imports),'unresolved import in '+n)
        deps[n]=set(imports)
        requests[n]=re.findall(r'^#print axioms ([\w.]+)$',content,re.M)
        require(len(requests[n])==content.count('#print axioms'),'obligations '+n)
    seen=set()
    active=set()
    def descend(n):
        if n in seen or n in base:
            return
        require(n not in active,'import cycle '+n)
        active.add(n)
        for k in deps[n]:
            descend(k)
        active.remove(n)
        seen.add(n)
    descend('Remate31')
    require({'finiteLink','exact31','boundary31','labelled31','value_from31','classify_from31',
             'three_from31','nontrivial_count_from31','count_from31',
             'improved_margin30','restricted_upper30','labelled30'}<=set(requests['Remate31']),
             'missing 30- and 31-point axiom queries')
    require(seen==set(names),'unreachable modules '+str(sorted(set(names)-seen)))
    require({'finite29','seven_formula','erdos_1020_7_4','seven_literal','seven_cases',
             'seven_population','seven_nontrivial','seven_classification','seven_nontrivial_count',
             'count30','count31','numbers32','count_seven','conjecture_three_seven'}<=set(requests['Conclusion']),
             'missing axiom queries')
    return {n:digest(p) for n,p in names.items()},requests,deps

def normalize(lines,requested):
    """Match axiom reports to the named declarations, allowing fully qualified names."""
    got={}
    for line in lines:
        if not line.strip():
            continue
        m=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",line)
        require(m is not None,'unexpected Lean output '+line[:180])
        n=m[1]
        match=[k for k in requested if n==k or n.endswith('.'+k)]
        require(len(match)==1 and match[0] not in got,'unexpected axiom report '+n)
        ax=set(m[2].split(', ')) if m[2] else set()
        require(ax<=ALLOWED,'unexpected axioms '+n+': '+str(ax-ALLOWED))
        got[match[0]]=line
    require(set(got)==set(requested),'axiom coverage '+str(set(requested)-set(got)))
    return sorted(got.values())

def verify_record(data, queries, core, record):
    require(record['status']=='verified' and record['modules']==len(data),'additional validation missing')
    require(record['leanchecker']==core['binary_sha256'] and
            record['base_sources']==core['sources'],'different dependency or kernel')
    require(record['lean']==core['release_checks']['lean'],'toolchain mismatch')
    sizes={'poslab':288,'neglab':358,'extras':32,'final':1,'branch':143,'formalpass':8}
    require(set(record['groups'])==set(sizes),'incorrect build partitions')
    for key,k in sizes.items():
        g=record['groups'][key]
        require(g['status']=='passed' and g['modules']==g['built']==g['replayed']==k,'incomplete group '+key)
        a,b=(datetime.fromisoformat(g[x]) for x in ('start','end'))
        require(a.tzinfo is not None and b.tzinfo is not None and a<=b,'time range for '+key)
    require(record['driver']==digest(HERE/'verifySplit.py'),'driver mismatch')
    require(record['source_manifest']==digest(HERE/'Fuentes.txt'),'source list mismatch')
    require(record['axioms']==digest(HERE/'Axiomas.txt'),'different axiom output')
    require(record['certificates']=={n:digest(PROJECT/('link' if n.startswith('Link') else 'seven')/(n+'.json'))
                                       for n in ('Present','Absent','LinkHigh','LinkLow')},'stale receipts')
    require(record['warnings']==0 and set(record['evidence'])==set(data),'missing or unclean build')
    for n,entry in record['base_objects'].items():
        require(core['evidence'][n]['build']['olean']==entry, 'wrong imported base object '+n)
    expected=[]
    for n,source in data.items():
        e=record['evidence'][n]
        require(e['source']==source and validhash(e['build']['olean']),'source/object '+n)
        group=('branch' if n.startswith(('SixGrid','LinkHigh','LinkLow')) else
               'formalpass' if n in {'CapaInicial','PrefijosBase','PrefijosMedia','HuecosSiete','Cortes31','Exceso31','Resultado31','Remate31'} else
               'final' if n=='Conclusion' else 'poslab' if n.startswith(('Grid','Present')) or n=='MargenTestigo'
               else 'neglab' if n.startswith('Absent') else 'extras')
        require(e['group']==group,'module group '+n)
        secs=e['build']['seconds']
        require((secs is None and n.startswith('Grid')) or (secs is not None and secs>=0),'build timing '+n)
        require(e['replay']['seconds']>=0,'replay timing '+n)
        replay=sha256(('replaying '+n+'\n').encode()).hexdigest()
        require(e['replay']['log']==replay,'wrong replay target '+n)
        body=e['messages']
        rows=normalize(body.splitlines(),queries[n])
        require(e['build']['log']==sha256(body.encode()).hexdigest(),'changed build output '+n)
        expected.extend(rows)
    require(sorted(set(expected))==(HERE/'Axiomas.txt').read_text(encoding='utf-8').splitlines(),
            'incomplete axiom list')
    require(len(set(expected))==record['distinct_declarations'] and len(expected)==record['reports'],
            'wrong declaration count')

def setup():
    files,queries,deps=sources()
    expected=''.join(files[n]+'  '+n+'.lean\n' for n in sorted(files))
    require((HERE/'Fuentes.txt').read_text(encoding='utf-8')==expected,'recorded Lean sources changed')
    record=read(PROJECT/'verification7.json')
    core=read(PROJECT/'verification.json')
    verify_record(files,queries,core,record)
    direct=set.union(*deps.values())-files.keys()
    base={p.stem:p for p in CORE.glob('*.lean')}
    reached=set()
    def descend(n):
        if n in reached:
            return
        reached.add(n)
        for t in re.findall(r'^(?:public )?import (\S+)',base[n].read_text(encoding="utf-8"),re.M):
            if t in base:
                descend(t)
    for n in direct:
        descend(n)
    require(reached==record['base_objects'].keys(),'external import list')
    print(f'{len(files)} additional modules, {sum(map(len,queries.values()))} axiom reports. Build record verified.',flush=True)
    return files,queries,record

def reproduce(files,queries,record,base,work,packages,jobs,resume):
    # Reuse a user-built base, never a downloaded archive of our Lean objects.
    sys.path.insert(0,str(CORE))
    import verify_lean as v
    env,pins=v.check_toolchain(packages,base)
    tool=Path(shutil.which('leanchecker') or '').resolve()
    require(tool.is_file() and tool.parent==Path(shutil.which('lean')).resolve().parent,'use the pinned Lean tools')
    identity=read(base/'inputs.json')
    require(identity=={'dependencies':pins, 'manifest':digest(CORE/'Fuentes.txt'),
                       'axioms':digest(CORE/'Axiomas.txt'),'script':digest(CORE/'verify_lean.py')},
            'different base sources or dependencies')
    progress=read(base/'progress.json')
    replay=read(base/'replay.json')
    require(progress['status']==replay['status']=='verified' and
            replay['identity']=={'build':digest(base/'progress.json'),'script':digest(CORE/'replay_lean.py'),
                                 'leanchecker':digest(tool)},'verify and replay the base first')
    mods,_,_,_,inputs=v.sources()
    require(set(mods)==set(progress['done'])==set(replay['done'])=={p.stem for p in base.glob('*.olean')},
            'unexpected base module list')
    for p,h in inputs.items():
        require(digest(base/p)==h,'changed base source '+p)
    for n in mods:
        require(digest(base/(n+'.olean'))==progress['done'][n]['olean'],'changed base object '+n)
        require(digest(base/'logs'/(n+'.log'))==progress['done'][n]['log'],'changed base output '+n)
        require(digest(base/'replays'/(n+'.log'))==replay['done'][n]['log']==
                sha256(('replaying '+n+'\n').encode()).hexdigest(),'changed replay '+n)
    require(not (base/'active').exists() and not (base/'replay-active').exists(),'unfinished base check')
    require(jobs>=1,'select at least one worker')
    if not resume:
        work.mkdir(parents=True,exist_ok=False)
        for n in files:
            shutil.copyfile(HERE/(n+'.lean'),work/(n+'.lean'))
    require({p.stem:digest(p)for p in work.glob('*.lean')}==files,'incorrect additional sources')
    sp.run([sys.executable,'-B',str(HERE/'verifySplit.py'),str(work),str(base),str(jobs),
            'resume' if resume else 'clean'],env=env,check=True)
    state=read(work/'status.json')
    require(state['status']=='passed' and set(state['done'])==set(state['replay'])==set(files),
            'incomplete kernel checks')
    for n in files:
        got=normalize((work/(n+'.log')).read_text(encoding='utf-8').splitlines(),queries[n])
        require(got==normalize(record['evidence'][n]['messages'].splitlines(),queries[n]),
                'different axiom report '+n)
    print('All additional modules built and replayed.',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--base',type=Path)
    p.add_argument('--build',type=Path)
    p.add_argument('--packages',type=Path,default=CORE/'.lake/packages')
    p.add_argument('--jobs',type=int,default=2,help='parallel Lean processes, default 2')
    p.add_argument('--resume',action='store_true')
    a=p.parse_args()
    require(bool(a.base)==bool(a.build) and (a.base or not a.resume),'use --base and --build together')
    data,requests,record=setup()
    if a.base:
        reproduce(data,requests,record,a.base.resolve(),a.build.resolve(),a.packages.resolve(),a.jobs,a.resume)
