"""Reproduce the exact arithmetic in the four-matching paper. No network access."""
from hashlib import sha256
from pathlib import Path
import gzip, os, platform, shlex, subprocess as sp, sys, tempfile
import tomllib

ROOT = Path(__file__).resolve().parent
DATA = ROOT / 'cuatro'
LEAN = ROOT / 'formal'

def require(cond, label):
    if not cond:
        raise RuntimeError(label)

def manifest(folder, name):
    lines = (folder / name).read_text(encoding="utf-8").splitlines()
    seen = set()
    for line in lines:
        digest, rel = line.split('  ', 1)
        p = (folder / rel).resolve()
        require(folder in p.parents and rel not in seen, 'invalid manifest entry')
        seen.add(rel)
        require(sha256(p.read_bytes()).hexdigest() == digest, 'SHA-256 mismatch for ' + rel)
    print(f'{name} verified, {len(lines)} files', flush=True)
    return seen

def report(mods):
    import json
    from datetime import datetime
    obj = json.loads((ROOT/'verification.json').read_text(encoding="utf-8"))
    require(obj['sources']==sha256((LEAN/'Fuentes.txt').read_bytes()).hexdigest() and
            obj['axioms']==sha256((LEAN/'Axiomas.txt').read_bytes()).hexdigest(), 'wrong audit inputs')
    req = set(mods)
    require(set(obj['evidence'])==req and len(req)==obj['modules'], 'incomplete module evidence')
    conf = json.loads((LEAN/'lake-manifest.json').read_bytes())
    require({d['name']:d['rev'] for d in conf['packages']}==obj['dependencies']['packages'], 'package pins')
    pin = (LEAN/'lean-toolchain').read_text().strip().split(':v')[-1]
    require('version '+pin+',' in obj['dependencies']['lean'], 'bad toolchain in audit')
    binary=obj["release_checks"]
    require(binary["leanchecker"]==obj["binary_sha256"] and
            {k:v["revision"] for k,v in binary['packages'].items()}==obj['dependencies']['packages'] and
            {k:v['url'] for k,v in binary['packages'].items()}=={p['name']:p['url'] for p in conf['packages']},
            'toolchain and repository pins')
    require(binary['asset'].startswith('lean-'+pin+'-') and
            binary['sha256'].startswith('sha256:') and len(binary['sha256'])==71, 'archive hash')
    require(obj['warnings']==0, 'unexpected build warnings')
    times = []
    for name in ('fresh_build','kernel_replay'):
        rec = obj[name]
        require(rec['status']=='verified' and rec['total']==len(req), 'incomplete '+name)
        times.extend(datetime.fromisoformat(rec[k]) for k in ('started','updated'))
    require(times==sorted(times), 'inconsistent timestamps')
    listed = (LEAN/'Axiomas.txt').read_text(encoding='utf-8').splitlines()
    require(len(listed)==obj['distinct_declarations'] and
            set(obj['used_axioms'])=={'propext','Classical.choice','Quot.sound'}, 'axiom coverage')
    controls={n:c['outcome'] for n,c in obj['lean_controls'].items()}
    keep={'positive','masked_bit'}
    fail={'profile','coefficient','cell','orientation','award','cap','hypothesis','conclusion'}
    require(controls=={k:'accepted' if k in keep else 'rejected' for k in keep|fail}, 'Lean controls')
    queries=0
    for m in req:
        evidence=obj['evidence'][m]
        data=(LEAN/(m+'.lean')).read_bytes()
        require(evidence['source']==sha256(data).hexdigest(),'source mismatch for '+m)
        require(evidence['replay']['log']==sha256(('replaying '+m+'\n').encode()).hexdigest(),
                'replay record for '+m)
        for start,phase in ((0,'build'),(2,'replay')):
            job=evidence[phase]
            require(job['seconds']>=0 and times[start]<=datetime.fromisoformat(job['finished'])<=times[start+1],
                    'inconsistent clock for '+m)
        queries+=sum(line.startswith(b'#print axioms ') for line in data.splitlines())
    require(queries==obj['axiom_reports'], 'axiom report count')
    print('Audit record agrees with the supplied sources and pins.',flush=True)


def check():
    files = manifest(ROOT, 'SHA256SUMS')
    require({'README.md','paper.pdf','paper.tex','CITATION.cff','LICENSE','LICENSE-DATA',
             'THIRD-PARTY-NOTICES.md','formal/LICENCIA-Formal-Conjectures.txt',
             'formal/LICENCIA-Bence-Muk.txt','.gitignore','.gitattributes','check.py',
             'formal/Fuentes.txt','formal/Axiomas.txt','formal/LEEME.md'}<=files,'incomplete package')
    tracked = manifest(LEAN, 'Fuentes.txt')
    require({'formal/'+name for name in tracked}<=files,'Lean file missing from release manifest')
    mods = tomllib.loads((LEAN / 'lakefile.toml').read_text())['lean_lib'][0]['roots']
    require(set(mods)=={p.stem for p in LEAN.glob('*.lean')}, 'invalid list of Lean roots')
    require({'Cierre','Completo','Articulo','Exactitud','PreguntaJung','Corolarios','Cuentas','FactorParticion','Cuadratica'}<=set(mods),
            'the main theorems are missing')
    sp.run([sys.executable,'-B',str(LEAN/'verify_lean.py')],check=True,cwd=LEAN)
    require({'formal/reconstruct.py','formal/replay_lean.py','formal/negative_lean.py'}<=files,'missing scripts')
    require({'verification.json','formal/MathlibModules.txt'}<=files,'missing audit record or import list')
    report(mods)
    require({'verification7.json','additional/Conclusion.lean','additional/Fuentes.txt',
             'additional/Axiomas.txt','additional/audit.py','additional/verifySplit.py',
             'seven/reproduce.py','seven/verify29.py','seven/check29.cpp','link/reproduce.py',
             'additional/Remate31.lean','link/certificados/High.txt.gz','link/certificados/Low.txt.gz'}<=files,'missing extension')
    extra=manifest(ROOT/'additional','Fuentes.txt')
    require({'additional/'+k for k in extra}<=files and len(extra)==796,'extension file list')
    require(sum(k.endswith('.lean') for k in files)==1502 and
            sum(k.endswith('.txt.gz') for k in files)==55,'release totals')
    sp.run([sys.executable,'-B',str(ROOT/'additional/audit.py')],check=True,cwd=ROOT)
    sp.run([sys.executable,'-B',str(ROOT/'seven/reproduce.py'),'--mode','metadata'],check=True,cwd=ROOT)
    sp.run([sys.executable,'-B',str(ROOT/'link/reproduce.py'),'--mode','metadata'],check=True,cwd=ROOT)
    print(f'{len(mods)+len(extra)} Lean sources listed. See README.md for separate Lean compilation.',flush=True)

def run(args, expected=None, source=None):
    if source:
        with gzip.open(DATA / source, 'rb') as stream:
            data = stream.read()
    else:
        data = None
    proc = sp.run(args, cwd=DATA, input=data, capture_output=True)
    if proc.returncode:
        raise RuntimeError(f'{args} failed on {source}\n' +
                           proc.stdout.decode(errors='replace')[-1000:] +
                           proc.stderr.decode(errors='replace')[-1000:])
    result = proc.stdout.decode('utf-8').replace('\r\n','\n')
    if expected:
        reference = (DATA / expected).read_text(encoding='utf-8')
        require(result == reference, 'different output for ' + expected)
    return result

def verify(tmp):
    cc = shlex.split(os.environ.get('CXX', 'c++'))
    flags = ['-std=c++17','-O3'] + shlex.split(os.environ.get('CXXFLAGS',''))
    if platform.system() == 'Darwin' and 'CXX' not in os.environ:
        headers = Path(sp.check_output(['xcrun','--show-sdk-path'],text=True).strip())/'usr/include/c++/v1'
        if headers.is_dir():
            flags.extend(['-isystem',str(headers)])
    for name in ['elementos','segundo']:
        run(cc + flags + [name+'.cpp','-o',str(tmp/name)])
    py = [sys.executable,'-B']
    for stem in ('3b','4b','5b','6','3m','4m','5m','6m'):
        r=stem[0]
        fn = 'k4r'+stem+'.txt.gz'
        run(py+['criterio.py',r,fn], 'criterio'+stem+'.txt')
        run([str(tmp/'elementos'),r], 'elementos'+stem+'.txt',fn)
        run(py+['controles.py',r,str(tmp/'elementos'),fn], 'controles'+stem+'.txt')
        print(fn, 'verified by both checkers',flush=True)
    run(py+['partition.py','--compare',str(LEAN),'--selftest'],'partition.txt')
    print('All 2,750 partition rows and eight Lean sources verified. 36 mutations rejected.',flush=True)
    run(py+['model_audit.py'],'model_audit.txt')
    print('Direct enumeration and orbit checks passed for 118 candidate examples.',flush=True)
    run(py+['ramas.py'],'ramas.txt')
    run(py+['segundo.py'],'segundo.txt')
    print('All conditional profiles and the branch checks passed', flush=True)
    tables = sorted(DATA.glob('k4r?s-*.txt.gz'))
    require(len(tables)==43, 'expected 43 tables')
    outputs = []
    for path in tables:
        name = path.name.split('-',1)[1].removesuffix('.txt.gz')
        outputs.append(run([str(tmp/'segundo'),name],source=path.name))
    expected = (DATA/'segundo-literal.txt').read_text(encoding='utf-8')
    require(sorted(''.join(outputs).splitlines())==sorted(expected.splitlines()),'conditional C++ results')
    print('All 43 conditional tables passed expanded verification', flush=True)
    run(py+['alterar.py',str(tmp/'segundo')],'segundo-controles.txt')
    print('All negative controls passed, 48 ordinary, 301 conditional and 36 partition', flush=True)
    sp.run([sys.executable,'-B',str(LEAN/'reconstruct.py')],check=True,cwd=LEAN)
    sp.run([sys.executable,'-B',str(ROOT/'seven/reproduce.py')],check=True,cwd=ROOT)
    sp.run([sys.executable,'-B',str(ROOT/'link/reproduce.py')],check=True,cwd=ROOT)

if __name__ == '__main__':
    require(__debug__ and sys.flags.optimize == 0, 'use Python with assertions enabled')
    require(len(sys.argv)==1 or sys.argv[1:]==['--files'], 'usage: python3 check.py [--files]')
    check()
    if len(sys.argv)==1:
        with tempfile.TemporaryDirectory() as tmp:
            verify(Path(tmp))
