"""Check both branches for seven-sets on 29 points. Run Python without -O."""
from ver_deuda import cabe,perfiles,accumulate
import gzip,sys
from pathlib import Path
if not __debug__:raise SystemExit('Es necesario activar las comprobaciones')
from math import comb
Y=(5,6,13,14,19,20,25,)
cases={"yes":([Y],[]),"no":([],[Y])}
def verify(file,mode,details=1):
 with gzip.open(file,'rt')as f:
    rank,k,n,D,d,p,B,I,a,*rest=map(int,f.readline().split());s=tuple(map(int,str(p)))
    assert rank==7 and n==29 and D==100000000 and 1<=d<D
    assert n==sum(s) and k==4 and str(p)=="111222222222221111"
    if mode=='yes':assert 2051*D<B<=2052*D and a==1
    else:assert mode=='no'and not a and not B and I==-1
    assert min(s)>=1 and max(s)<=2 and s[:3]==(1,1,1)
    assert a in (0,1) and len(rest)==2
    P=rest[:a];N=rest[a+1:];assert rest[a]==len(N) and (I in P or not a)
    V=perfiles(s,rank)
    W=[1<<sum(b==2 and t==1 for b,t in zip(s,v))for v in V]
    inter=[any(v[:3])for v in V]
    fix=[cabe(s,[v],[4])for v in V]
    C=[w*D if a else -w*D for a,w in zip(inter,W)]
    if a:C[I]-=B
    assert sum(W)==comb(n,rank)
    def before(i,j):return all(b>=c for b,c in zip(accumulate(V[i]),accumulate(V[j])))
    for p in P+N:assert W[p]==1 and not inter[p] and 0<=p<len(V)
    def literal(idx):
        return tuple(j for j,t in enumerate(k for b,z in zip(s,V[idx]) for k in [int(z>0)]*b) if t)
    assert ([literal(i)for i in P],[literal(i)for i in N])==cases[mode]
    for i in range(len(V)):
        if inter[i]:
            assert not fix[i];fix[i]=any(before(i,j)for j in P)
        else:
            fix[i]=fix[i]or any(before(j,i)for j in N)or any(cabe(s,[V[i],V[j]],[m,4-m])for j in P for m in range(1,4))
    assert all(not fix[j]for j in P)
    rep=[(),(1,3),(2,2),(3,1),(2,1,1),(1,2,1),(1,1,1,1),(1,1,2),(2,1,1),(1,2,1),(1,1,1,1)]
    cnt=[0]*(7+4*len(P))
    for idx,l in enumerate(f,2):
        h,t,*a=map(int,l.split())
        assert 0<=t<len(cnt) and 0<h<10**18 and all(0<=i<len(V)for i in a)
        cnt[t]+=1
        if t==0:
            assert len(a)==2 and inter[a[0]]==inter[a[1]]
            assert before(*a) if inter[a[0]]else before(*a[::-1])
        else:
            typ=t if t<=6 else 7+(t-7)%4
            add=[]if t<=6 else[P[(t-7)//4]]
            assert len(a+add)==len(rep[typ])and not inter[a[0]] and all(inter[i]for i in a[1:])
            if not cabe(s,[V[i]for i in a+add],rep[typ]):raise ValueError(('prefijo',idx,t,a,add))
        C[a[0]]+=h
        for i in a[1:]:C[i]-=h
    assert 0<sum(cnt)<=2000000
    assert min(c-d*w for c,w,t in zip(C,W,fix)if not t)>=0
    if details:print('ok',Path(file).name,'P',P,'N',N,'tipos',cnt,'filas',sum(cnt),'premio',B,'D',D,flush=True)
    return (P,N,V)
if __name__=="__main__":verify(sys.argv[2],sys.argv[1])
