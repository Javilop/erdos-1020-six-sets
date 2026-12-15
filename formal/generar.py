"""Emit Lean terms for the four-matching certificates. The kernel checks the result."""
import gzip,sys
from itertools import accumulate
from math import comb
from pathlib import Path
src=Path(__file__).resolve().parent
def words(s,r):
    if not s:
        if not r:yield ()
        return
    for v in range(max(0,r-sum(s[1:])),min(r,s[0])+1):
        for y in words(s[1:],r-v):yield (v,*y)

def packed(v):
    return sum(a<<(6*i)for i,a in enumerate(v))

def point(s,v):
    a=[];b=[];k=0
    for j,u in zip(s,v):
        if j==2:
            a.append(k+(u==2));b.append(k+(u>0))
        k+=u
        a.append(k);b.append(k)
    return a,b

def coupling(P,A):
    flips=[[0]*len(P[A[0]][0])for a in A]
    for j in range(len(flips[0])):
        part=[i for i,a in enumerate(A) if P[a][0][j]!=P[a][1][j]]
        z=len(part)//2
        for v in part[-z:] if z else []:
            assert v>0
            flips[v][j]=1
    return [packed(f)for f in flips[1:]]

def table(names,l,r,perm,d=1,bit=0):
    if l+1==r:
        i,v=names[l]
        perm[i]=bit
        return v
    j=(l+r)//2
    return '(.fork '+table(names,l,j,perm,2*d,bit)+' '+table(names,j,r,perm,2*d,bit+d)+')'

def data(r,archivo=None):
    if r==2:archivo=src/'pares13.gz'
    if not archivo:archivo=src/'..'/'cuatro'/('k4r%dm.txt.gz'%r)
    with gzip.open(archivo,'rt')as f:
        rank,k,n,D,d,p=f.readline().split();s=list(map(int,p))
        n=int(n);D=int(D)
        assert int(rank)==r and int(k)==4 and (n==4*r+1 or (r,n)==(2,13))
        V=list(words(s,r))
        P=[point(s,v)for v in V]
        fixed=[int(j in set(accumulate(s)))for j in range(1,n+1)]
        code=[packed([x*m for x,m in zip(a,fixed)])for a,b in P]
        assert len(set(code))==len(V)
        perm={}
        names=sorted([(j,'(.one ⟨%d,%d⟩ 0 0)'%(packed(a),packed(b)))for j,(a,b)in enumerate(P)],key=lambda p:code[p[0]])
        tree=table(names,0,len(V),perm)
        rows=[]
        for l in f:
            w,t,*u=map(int,l.split())
            a=[perm[x]for x in u]
            if t==0:
                if any(V[u[0]][:3]):a=a[::-1]
                row='ord',[w,*a]
            elif t<=3:row='two',[w,t,*a]
            elif t<=5:
                if t==5:a[0],a[1]=a[1],a[0]
                row='three',[w,*a]
            else:row='four',[w,*a,*coupling(P,u)]
            rows.append(row)
    return n,r,packed(fixed),D,comb(n,r)-comb(n-3,r),tree,rows

def atom(u):return '.'+u[0]+' '+' '.join(map(str,u[1]))
def standard(r):
    n,r,m,D,B,tree,rows=data(r)
    head='import Carga\n\nnamespace Four\nset_option maxHeartbeats 0\nset_option maxRecDepth 90000\n'
    out=head+f'\ndef init{r} : State := ⟨{tree},0⟩\n\n'
    out+=f'def batch{r} : List Row := [\n  '+',\n  '.join(map(atom,rows))+']\n\n'
    test=f'cert {n} {r} {m} {D} {B} init{r} batch{r}'
    out+=f'theorem check{r} : {test} = true := by decide +kernel\n\n'
    out+=f'theorem upper{r} : Claim {n} {r} {B} := cert_sound (by decide) (by decide) check{r}\n\n'
    out+=f'#print axioms upper{r}\nend Four\n'
    (src/f'Base{r}.lean').write_text(out)
    print(r,n,B,len(rows),len(out),flush=True)
from itertools import combinations
def make2():
    n=13
    V=list(combinations(range(n),2))
    names={v:i for i,v in enumerate(V)}
    def word(v):return tuple(int(i in v)for i in range(n))
    ids={v:j for j,v in enumerate(sorted(V,key=word))}
    with gzip.GzipFile(src/'pares13.gz','wb',mtime=0)as g:
        g.write(b'2 4 13 1 0 1111111111111\n')
        for h,e in enumerate(combinations(range(3,7),2)):
            a=[ids[e]]+[ids[(j,7+(h+j)%6)]for j in range(3)]
            g.write(('1 6 '+' '.join(map(str,a))+'\n').encode())

if __name__=='__main__':
    if '2' in sys.argv:make2()
    for x in sys.argv[1:]:standard(int(x))
