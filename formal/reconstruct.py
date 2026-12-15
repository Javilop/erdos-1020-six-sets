#!/usr/bin/env python3
"""Regenerate the large Lean declarations byte for byte from the paper's tables.

This optional cross-check runs generators in a new temporary directory.
The Lean kernel checks their products without trusting any of this code.
Python 3.11+, no third-party packages, no network. Run with assertions enabled.
"""
from pathlib import Path
import gzip
import re
import shutil
import subprocess as sp
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parent
DATA = ROOT.parent/'cuatro'
GENERATORS = 'generar tandas sectores margenes bonos hipotesis'.split()
AUXILIARY = {'c4', 'c50', 'c510', 'c511', 'inA', 'inC', 'outB', 'outC'}
PROGRAM = """
import generar, tandas, sectores, margenes, hipotesis, sys
generar.make2()
generar.standard(2)
generar.standard(3)
tandas.chunked(4,320)
sectores.output(5,320,per=5)
sectores.output(6,300,per=6)
margenes.run(5)
margenes.run(6)
for s in sys.argv[1:]:
    hipotesis.launch(s)
"""
def require(test, name):
    if not test:
        raise RuntimeError(name)
def check():
    require(__debug__ and sys.flags.optimize == 0, 'use Python with assertions enabled')
    cfg = tomllib.loads((ROOT/'lakefile.toml').read_text(encoding='utf-8'))
    modules = cfg['lean_lib'][0]['roots']
    branches = sorted(m[3:] for m in modules if re.fullmatch(r'Imp[a-zA-Z0-9]+',m))
    require(len(branches)==len(set(branches))==35,'expected 35 branch certificates')
    tables = {p.name.split('-')[1].split('.')[0]:p for p in DATA.glob('k4r?s-*.txt.gz')}
    require(set(tables)-set(branches)==AUXILIARY and len(tables)==43, 'conditional set')
    strong = [tables[k] for k in branches]
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        gen, sources = tmp/'scripts', tmp/'cuatro'
        gen.mkdir()
        sources.mkdir()
        for g in GENERATORS:
            shutil.copyfile(ROOT/(g+'.py'),gen/(g+'.py'))
        for p in strong + [DATA/f'k4r{r}m.txt.gz' for r in range(3,7)]:
            shutil.copyfile(p,sources/p.name)
        proc = sp.run([sys.executable,'-B','-c',PROGRAM]+branches, cwd=gen,
                      stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
        require(proc.returncode==0, 'generator error\n'+proc.stdout[-1600:])
        expected = {m for m in modules if re.fullmatch(
            r'Imp[a-zA-Z0-9_]+|Caso[56](_[0-9]+)?|Base[23]|Clases4|Margen[56]',m)}
        generated = {p.stem for p in gen.glob('*.lean')}
        require(generated==expected, 'module list mismatch '+str(generated^expected))
        byte_count = total = conditional = 0
        for f in sorted(gen.glob('*.lean')):
            data = f.read_bytes()
            require(data==(ROOT/f.name).read_bytes(), 'different Lean file '+f.name)
            byte_count += len(data)
            rows = len(re.findall(rb'^  \.(?:ord|two|three|four) ',data,re.M))
            total += rows
            if f.stem.startswith('Imp'):
                conditional += rows
        supplied = 0
        for p in strong:
            with gzip.open(p) as g:
                supplied += sum(1 for _ in g)-1
        require(supplied==673377 and conditional>=supplied, 'conditional row count')
        require(total-conditional==6+397+2395+12995+58347,'ordinary row count')
        print(len(expected),'Lean files match exactly,',byte_count,'bytes')
        print(4,'ordinary stability tables, one auxiliary rank-two construction')
        print(len(branches),'conditional tables,',supplied,'input rows,',
              conditional-supplied,'additional rows,',conditional,'translated rows')

if __name__ == '__main__':
    check()
