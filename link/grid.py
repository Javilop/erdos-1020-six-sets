"""Deterministic Lean files for the common 29-point coordinate grid.
All preliminary checks in Python are duplicated by the Lean kernel.
"""
from pathlib import Path
import sys
from itertools import accumulate
from generar import point,packed,words

S=tuple(map(int,'1112222222222222'))
R,N=6,sum(S)
ends=set(accumulate(S))
mask=packed([int(i+1 in ends)for i in range(N)])
W=20
cap=164
head="""
namespace Four.Projected
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option Elab.async false
set_option exponentiation.threshold 16384
"""
def write(root,mod,imports,body):
    data=''.join('import '+x+'\n' for x in imports)+head+'\n'.join(body)+'\nend Four.Projected\n'
    (root/(mod+'.lean')).write_text(data,encoding='utf-8')
    return mod
def positions():
    V=list(words(S,R))
    P=[point(S,v) for v in V]
    A=sorted((packed([t*int(i+1 in ends)for i,t in enumerate(a)]),packed(a),packed(b),j)for j,(a,b)in enumerate(P))
    assert len(A)==33137 and all(x[0]<y[0]for x,y in zip(A,A[1:]))
    return A

def block(l,h,depth=0):
    if not depth:return [(l,h)]
    m=(l+h)//2
    return block(l,m,depth-1)+block(m,h,depth-1)

def join(t,op):
    if len(t)==1:return t[0]
    assert len(t)%2==0
    k=len(t)//2
    return '('+op+' '+join(t[:k],op)+' '+join(t[k:],op)+')'

def sub(l,h,cap):
    if h-l<=cap:yield l,h
    else:
        m=(l+h)//2
        yield from sub(l,m,cap)
        yield from sub(m,h,cap)

def grid(root,depth=3):
    A=positions()
    modules=[]; stems=[]; proofs=[]
    for i,(l,h)in enumerate(block(0,len(A),depth)):
        out=[]; names=[]; pfs=[]
        for a,b in sub(l,h,cap):
            pieces=[]
            for e,f in sub(a,b,W):
                p=sum((lo+(hi<<192))<<(384*k) for k,(key,lo,hi,_) in enumerate(A[e:f]))
                out.append(f'def p{e} : ℕ := {hex(p)}')
                pieces.append(f'(address {f-e} p{e} 0)')
            name=f'a{a}'
            names.append(name);pfs.append('h'+name)
            out.append(f'def {name} : Sheet := '+join(pieces,'.fork'))
            out.append(f'lemma h{name} : beforeRun {N} {R} {mask} ⟨{name},0⟩ = true := by decide +kernel')
        name=f'zero{i}'
        stems.append(name);proofs.append('h'+name)
        out.append(f'def {name} : Sheet := '+join(names,'.fork'))
        out.append(f'lemma h{name} : beforeRun {N} {R} {mask} ⟨{name},0⟩ = true := '+join(pfs,'readyPair'))
        modules.append(write(root,'SixGridPart'+str(i),['Cupones'],out))
    out=['def start : State := ⟨'+join(stems,'.fork')+',0⟩',
         f'lemma master : beforeRun {N} {R} {mask} start = true := '+join(proofs,'readyPair'),
         '#print axioms master']
    write(root,'SixGridStart',modules,out)
    print(len(A),mask,len(modules),flush=True)

if __name__=='__main__':grid(Path(sys.argv[1])if len(sys.argv)>1 else Path.cwd())
