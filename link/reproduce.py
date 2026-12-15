#!/usr/bin/env python3
"""Replay both auxiliary rank-six integer certificates and reconstruct the generated Lean input.

Use Python 3.11+ with assertions enabled. No solver or Python packages are needed.
This script checks arithmetic and reproducibility. The Lean proof runs separately.
"""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import shlex
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
BRANCHES = [
    ('yes','High','LinkHigh',48923,48939,32,220650989999999,220650),
    ('no','Low','LinkLow',36454,38852,25,220650989999999,220650),
]

def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def compile_cpp(tmp, sanitize):
    exe = tmp / 'check29'
    command = shlex.split(os.environ.get('CXX','c++'))
    flags = ['-std=c++20','-O3'] + shlex.split(os.environ.get('CXXFLAGS',''))
    if platform.system() == 'Darwin' and 'CXX' not in os.environ:
        headers = Path(sp.check_output(['xcrun','--show-sdk-path'],text=True).strip())/'usr/include/c++/v1'
        if headers.is_dir():
            flags.extend(['-isystem',str(headers)])
    if sanitize:
        flags.extend(['-fsanitize=undefined','-fno-sanitize-recover=all'])
    sp.run(command+flags+['certificados/ver29T.cpp','-o',str(exe)],cwd=HERE,check=True)
    return exe

def replay(py, exe, key, src, damaged=False):
    a=sp.run([sys.executable,'-B',str(py),key,str(src)],cwd=HERE,capture_output=True)
    with gzip.open(src,'rb') as f:
        b=sp.run([str(exe),key],cwd=HERE,input=f.read(),capture_output=True)
    if damaged:
        require(a.returncode==1 and (b'AssertionError' in a.stderr or b'ValueError' in a.stderr),
                'Python did not correctly reject '+src.name+' '+str(a))
        require(b.returncode==1 and b.stderr.strip()==b'fila rechazada',
                'C++ did not correctly reject '+src.name+' '+str(b))
        return
    for p in (a,b):
        if p.returncode!=0 or p.stderr:
            raise RuntimeError('failed on '+src.name+' '+p.stderr.decode(errors='replace')[-1000:])
    return (a.stdout+b.stdout).decode().splitlines()

def mutations(exe, key, src, tmp):
    with gzip.open(src,'rt') as f:
        h=list(map(int,next(f).split()))
        x=list(map(int,next(f).split()))
        rest=f.read()
    def change(row,i,v):
        c=row.copy()
        c[i]=v
        return c
    # Hold the indicated parse, domain, and row tests fixed across both branches.
    # A row-cut table tests the final residuals separately with one valid row.
    other='no' if key=='yes' else 'yes'
    bad=[
        ('branch',other,h,x), ('size',key,change(h,2,28),x),
        ('scale',key,change(h,3,10**7),x), ('residual',key,change(h,4,0),x),
        ('pivot',key,change(h,9 if key=='yes' else 11,0),x),
        ('deduction',key,change(h,6,0 if key=='yes' else 1),x),
        ('zero_weight',key,h,change(x,0,0)),
        ('tag',key,h,change(x,1,7+4*h[8])),
        ('profile',key,h,change(x,2,33137)),
        ('interior',key,h,change(x,3,x[2])),
        ('arity',key,h,x+[0]),
        ('bonus_index',key,change(h,7,0),x), ('truncated',key,h,x)
    ]
    for tag,k,header,row in bad:
        path=tmp/(key+'-'+tag+'.gz')
        with gzip.open(path,'wt',compresslevel=1) as f:
            print(*header,file=f)
            print(*row,file=f)
            if tag!='truncated': f.write(rest)
        replay(HERE/'certificados'/'ver29T.py', exe, k, path, True)
    return len(bad)

def records():
    for key,stem,prefix,rows,n,groups,rhs,v in BRANCHES:
        path=HERE/'certificados'/(stem+'.txt.gz')
        expected=(HERE/'certificados'/'ver29T.txt').read_text(encoding='utf-8').splitlines()
        offset=1 if key=='yes' else 2
        h=digest(path)
        require(len(expected)==6 and 'ok '+path.name in expected[offset],'certificate '+stem)
        data=json.loads((HERE/(prefix+'.json')).read_text(encoding='utf-8'))
        require(data==dict(scale=10**9,strict=False,numerator=rhs,target=v,rows=n,
                           groups=groups,limit=260,per=6,sha256=h), 'ledger metadata '+stem)
        require(rhs//10**9==v, 'incorrect integer bound')
        require('filas '+str(rows)+' ' in expected[offset] and 'instancias='+str(rows*8192)+' ' in expected[offset+2],
                'row or expansion count')
        yield key,path,prefix,[expected[offset],expected[offset+2]]

def reconstruct(tmp):
    # The only project Python import outside this directory is formal/generar.py.
    env=dict(os.environ,PYTHONPATH=str(PROJECT/'formal'),PYTHONDONTWRITEBYTECODE='1')
    target=tmp/'rebuilt'
    target.mkdir()
    def run(*args):
        sp.run([sys.executable,'-B',*map(str,args)],cwd=HERE,check=True,env=env)
    run('grid.py',target)
    for key,path,prefix,expected in records():
        run('splitT.py',path,target,prefix,260,6)
    paths={f.name:f for f in (PROJECT/'additional').glob('*.lean')
           if f.stem.startswith(('SixGrid','LinkHigh','LinkLow'))}
    require(len(paths)==143, 'expected 143 generated sources')
    paths.update({p+'.json':HERE/(p+'.json') for p in ['LinkHigh','LinkLow']})
    require({f.name for f in target.iterdir()}==set(paths),'unexpected generated files')
    for n,path in paths.items():
        require(digest(target/n)==digest(path),'reconstruction mismatch '+n)
    print('All 143 generated Lean sources and both receipts match.',flush=True)

def main():
    require(__debug__ and sys.flags.optimize==0,'use Python with assertions enabled')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mode',choices=('all','tables','sources','metadata'),default='all')
    parser.add_argument('--sanitize',action='store_true',help='check for C++ undefined behaviour')
    opts=parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d)
        if opts.mode=='metadata':
            require(len(list(records()))==2,'missing receipts')
            return
        if opts.mode in ('all','tables'):
            exe=compile_cpp(tmp,opts.sanitize)
            count=0
            for key,src,prefix,expected in records():
                require(replay(HERE/'certificados'/'ver29T.py',exe,key,src)==expected,
                        'checker output differs from reference '+src.name)
                print(prefix+' passed both checks.',flush=True)
                count+=mutations(exe,key,src,tmp)
            print(count,'altered inputs rejected by both programs.',flush=True)
        if opts.mode in ('all','sources'):
            reconstruct(tmp)

if __name__=='__main__':
    main()
