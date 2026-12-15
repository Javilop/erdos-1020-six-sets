#!/usr/bin/env python3
"""Independent integer check of the partition-size stability certificates.
Profiles written left-to-right omit the last singleton. The Lean generator
reverses the profiles and places the singleton first, as required by tiles.
Python 3.11+. No solver and no third-party packages are needed.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod
from pathlib import Path
import argparse

HOME = Path(__file__).resolve().parent

def inputs(r):
    widths = (3,) + (4,)*(r-1)
    def layer(k):
        return {''.join(map(str,p)):prod(comb(b,v) for b,v in zip(widths,p))
                for p in product(*(range(d+1) for d in widths)) if sum(p)==k}
    return widths,layer(r),layer(r-1)

def quiet(z):
    return all(sum(map(int,z[:i+1]))<=i for i in range(len(z)))

def read(r,records=None):
    if records is None:records=(HOME/f'stability{r}.txt').read_text().splitlines()
    rank,p,q,scale,n=map(int,records[0].split())
    assert (rank,n)==(r,len(records)-1) and scale>0 and q>p>0
    widths,A,Z=inputs(r)
    assert sum(A.values())==comb(4*r-1,r)
    assert sum(Z.values())==comb(4*r-1,r-1)
    assert sum(v for a,v in Z.items() if quiet(a))*(3*r+1)==comb(4*r,r)
    charge,paid=Counter(),Counter()
    rows=[]
    for rec in records[1:]:
        amount,a,b,c,d=rec.split()
        l=int(amount)
        assert l>0 and all(t in A for t in (a,b,c)) and d in Z
        assert tuple(sum(map(int,col)) for col in zip(a,b,c,d))==widths
        for t in (a,b,c):charge[t]+=l
        paid[d]+=l
        rows.append((l,a,b,c,d))
    assert all(charge[a]<=w*p*scale for a,w in A.items())
    assert all(quiet(d) or paid[d]>=w*q*scale for d,w in Z.items())
    assert sum(charge.values())==3*sum(paid.values())
    result=Fraction(q+p,q-p)
    if r==3:
        # Sixth-units for the three-block example, with p in the last singleton.
        def score(t):return int(t[1])+2*int(t[2])
        y={a:max(0,score(a)-2) for a in A}
        x={d:0 if quiet(d) else 6-score(d) for d in Z}
        assert all(0<=v<=6 for v in [*x.values(),*y.values()])
        assert all(v>=score(a)-2 for a,v in y.items())
        assert all(v<=6-score(d) for d,v in x.items())
        Y=sum(y[a]*w for a,w in A.items())
        E=sum(x[d]*w for d,w in Z.items())
        assert (Y,E)==(224,150)
    else:
        # Omit the penultimate point and all forced sets.
        Y=comb(4*r-2,r-1)
        E=Y-Y//r
        assert r*(Y-E)==Y
    assert Y>E and result==Fraction(Y+E,Y-E)
    print(f'r={r}  profiles={len(A)}+{len(Z)}  rows={n}  upper=lower={result}')
    return widths,A,Z,p*scale,q*scale,rows

def generate(r):
    widths,A,Z,p,q,rows=read(r)
    def toList(t):
        return '['+','.join(map(str,reversed(t)))+']'
    def book(data):
        loc={}
        def go(items,i=0,step=1):
            if len(items)==1:
                loc[items[0]]=i
                return f'(.line {toList(items[0])} 0)'
            mid=len(items)//2
            return '(.fork '+go(items[:mid],i,step*2)+'\n    '+go(items[mid:],i+step,step*2)+')'
        return go(sorted(data)),loc
    left,ai=book(A)
    right,zi=book(Z)
    lines=[f'⟨{ai[a]},{ai[b]},{ai[c]},{zi[d]},{l}⟩' for l,a,b,c,d in rows]
    chunks=[',\n  '.join(lines[i:i+35])for i in range(0,len(lines),35)]
    cell='\n'.join(f'def pack{i} : List Ticket := [\n  {ch}]\n' for i,ch in enumerate(chunks))
    order=' ++ '.join(f'pack{i}' for i in range(len(chunks)))
    ns=f'Partition{r}'
    return f'''import Ejecutar

open Finset Erdos1020Proof
namespace Four.LP.Blocks.{ns}
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def widths : List ℕ := {toList(widths)}
def firstRow : Balance := ⟨{left},
  {right}⟩

{cell}
def program : List Ticket := {order}

theorem upper {{x : Edge {4*r} → ℝ}} (G : PartitionTests x {r})
    {{i : Fin {4*r}}} (hi : i.val+1 = {4*r}) :
    ({q}:ℝ)*escaped x i {r} ≤ ({p}:ℝ)*holes x i {r} := by
  have t := certificate (by decide : 0 < {r}) (by decide : 4*{r} = {4*r}) G hi
    (p:={p}) (q:={q}) (w:=widths) firstRow program rfl
    (by decide +kernel) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at t
  exact t

#print axioms Four.LP.Blocks.{ns}.upper

end Four.LP.Blocks.{ns}
'''

def sources(r):
    s=generate(r)
    if r<7:
        return {f'Partir{r}.lean':s}
    # Reuse the same kernel verifier. Split the largest case so that the
    # table and the two checks can be processed in separate Lean invocations.
    ns='Four.LP.Blocks.Partition7'
    i=s.index('theorem upper')
    receipts=s[:i]+'\nend '+ns+'\n'
    initial=('import Recibos7\n\nnamespace '+ns+'\nset_option maxHeartbeats 0\n'
             'set_option maxRecDepth 16384\n\ntheorem first : starts widths 7 firstRow = true := '
             'by decide +kernel\n\nend '+ns+'\n')
    output=(s[:s.index('def widths')].replace('import Ejecutar','import Inicio7')+
            s[i:].replace('(by decide +kernel) (by decide +kernel)','first (by decide +kernel)'))
    return {'Recibos7.lean':receipts,'Inicio7.lean':initial,'Salida7.lean':output}

def controls(r):
    recs=(HOME/f'stability{r}.txt').read_text().splitlines()
    amount,a,b,c,d=recs[1].split()
    rank,p,q,scale,n=map(int,recs[0].split())
    def change(i,line):
        bad=recs.copy()
        bad[i]=line
        try:read(r,bad)
        except AssertionError:return
        raise RuntimeError(f'mutated input accepted for rank {r}, line {i}')
    change(0,f'{rank} {p} {q} {scale} {n+1}')
    change(0,f'{rank} {p} {q+1} {scale} {n}')
    change(1,f'{int(amount)-1} {a} {b} {c} {d}')
    change(1,f'{p*scale*comb(4*r,r)+1} {a} {b} {c} {d}')
    change(1,f'{amount} {d} {b} {c} {d}')
    candidate=next(w for w in inputs(r)[1] if w!=a)
    change(1,f'{amount} {candidate} {b} {c} {d}')
    return 6

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run Python without -O')
    args=argparse.ArgumentParser()
    args.add_argument('--write',type=Path)
    args.add_argument('--compare',type=Path)
    args.add_argument('--selftest',action='store_true')
    opt=args.parse_args()
    for r in range(2,8):
        for name,body in sources(r).items():
            if opt.write:(opt.write/name).write_text(body,encoding='utf-8')
            if opt.compare:assert (opt.compare/name).read_bytes()==body.encode('utf-8'), name
    if opt.selftest:print(sum(map(controls,range(2,8))),'mutations rejected')
