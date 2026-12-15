"""Prueba condicional del segundo máximo. Por perfiles. Usar Python sin -O."""
from criterio import *
from pathlib import Path
if not __debug__:raise SystemExit('Es necesario activar las comprobaciones')
E=tuple(range(3,9))
A=(3,4,13,14,19,20)
B=(5,6,9,10,17,18)
C=(7,8,13,14,17,18)
cases={'inA':([A],[]),'outB':([E],[A,B]),'inC':([B,C],[A]),'outC':([B],[A,C])}
Z=tuple(range(17,23))
for pos,neg in cases.values():neg.append(Z)
X=(5,6,10,11,16,17)
Y=(3,4,8,14,15,24)
H=(3,4,5,6,7,9)
sizes={m:(6,25)for m in cases}
cases.update({'ia':([X],[]),'ib':([Y],[X]),'ob':([H],[X,Y])})
sizes.update({m:(6,26)for m in ('ia','ib','ob')})
for r in range(2,6):
    mode='u'+str(r)
    sizes[mode]=(r,26)
    cases[mode]=([tuple(range(3,3+r))],[])
cotas = {}
mas = {
    'l2': (2, 16, 10, [(3,4)], []),
    'c3': (3, 13, 2, [(3,4,5)], [(8,9,10)]),
    'c4': (4, 17, 15, [(3,4,5,6)], [(11,12,13,14)]),
    'c50': (5, 21, 154, [(3,4,5,6,7)], [(14,15,16,17,18),(3,8,9,14,15)]),
    'c510': (5, 21, 154, [(3,8,9,14,15)], [(14,15,16,17,18),(4,5,12,13,18)]),
    'c511': (5, 21, 154, [(3,8,9,14,15),(4,5,12,13,18)], [(14,15,16,17,18)]),
    'a30': (3, 14, 18, [(3,4,6)], [(5,6,13),(3,4,13)]),
    'a31': (3, 14, 18, [(3,4,13)], [(5,6,13)]),
    'b30': (3, 15, 33, [(3,4,6)], [(5,6,14),(3,4,13)]),
    'b31': (3, 15, 33, [(3,4,13)], [(5,6,14)]),
    'sinW': (3, 16, 45, [(3,4,6)], [(3,4,15)]),
    'conY': (3, 16, 45, [(3,5,6)], []),
    'a400': (4, 18, 121, [(3,4,5,7)], [(5,6,16,17),(5,7,10,11),(3,4,10,11)]),
    'a401': (4, 18, 121, [(3,4,10,11)], [(5,6,16,17),(5,7,10,11)]),
    'a41': (4, 18, 121, [(5,7,10,11)], [(5,6,16,17)]),
    'b40': (4, 19, 216, [(3,4,5,7)], [(5,6,17,18),(3,4,7,16)]),
    'b41': (4, 19, 216, [(3,4,7,16)], [(5,6,17,18)]),
    'd40': (4, 20, 286, [(3,4,5,7)], [(3,4,12,13)]),
    'd41': (4, 20, 286, [(3,4,12,13)], []),
    'a50': (5, 22, 931, [(3,4,5,6,8)], [(5,6,19,20,21),(3,4,8,15,16)]),
    'a510': (5, 22, 931, [(3,4,8,15,16)], [(5,6,19,20,21),(5,6,8,15,16)]),
    'a511': (5, 22, 931, [(5,6,8,15,16)], [(5,6,19,20,21)]),
    'd50': (5, 23, 1365, [(3,4,5,6,8)], [(3,4,8,15,16)]),
    'd51': (5, 23, 1365, [(3,4,8,15,16)], []),
}
for mode,(r,n,q,U,Zs) in mas.items():
    sizes[mode]=(r,n)
    cases[mode]=U,Zs
    if (r,n) in cotas:assert cotas[r,n]==q
    cotas[r,n]=q
estrechas = {4:17,5:172,6:1688}
fuertes = {m+'Plus':m for m,(r,n) in sizes.items() if r>=4 and n==4*r+1}
for name,base in fuertes.items():
    sizes[name]=sizes[base]
    cases[name]=cases[base]
def nombre(mode):return 'k4r%ds-%s.txt.gz'%(sizes[mode][0],mode)
def verify(file,mode,details=1):
 with gzip.open(file,'rt')as f:
    rank,k,n,D,d,p,B,I,a,*rest=map(int,f.readline().split());s=tuple(map(int,str(p)))
    assert (rank,n)==sizes[mode]
    minimo=estrechas[rank] if mode in fuertes else rmin(n,rank)
    assert n==sum(s) and k==4 and D>0 and d>=1 and minimo==B//D+1
    assert min(s)>=1 and max(s)<=2 and s[:3]==(1,1,1)
    P=rest[:a];N=rest[a+1:];assert rest[a]==len(N) and I in P
    V=perfiles(s,rank)
    W=[1<<sum(b==2 and t==1 for b,t in zip(s,v))for v in V]
    inter=[any(v[:3])for v in V]
    fix=[cabe(s,[v],[4])for v in V]
    C=[w*D if a else -w*D for a,w in zip(inter,W)];C[I]-=B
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
    if mode in fuertes:
        def earliest(v):
            out=[];offset=0
            for b,t in zip(s,v):
                out.extend(range(offset,offset+t))
                offset+=b
            return out
        for i,v in enumerate(V):
            if all(x>=rank+1+3*j for j,x in enumerate(earliest(v))):fix[i]=True
    assert all(not fix[j]for j in P)
    rep=[(),(1,3),(2,2),(3,1),(2,1,1),(1,2,1),(1,1,1,1),(1,1,2),(2,1,1),(1,2,1),(1,1,1,1)]
    cnt=[0]*(7+4*len(P))
    for idx,l in enumerate(f,2):
        h,t,*a=map(int,l.split())
        assert 0<=t<len(cnt) and h>0 and all(0<=i<len(V)for i in a)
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
    assert min(c-d*w for c,w,t in zip(C,W,fix)if not t)>=0
    if details:print('ok',Path(file).name,'P',P,'N',N,'tipos',cnt,'filas',sum(cnt),'premio',B,'D',D,flush=True)
    return (P,N,V)
def rmin(n,r):
 if (r,n) in cotas:return cotas[r,n]
 if n==25 and r==6:return comb(25,6)-comb(22,6)-comb(23,6)+1
 assert n==26 and 2<=r<=6
 return comb(17,r-1)
if __name__=='__main__':
 if len(sys.argv)==3:verify(sys.argv[2],sys.argv[1])
 elif len(sys.argv)==1:
    for mode in cases:verify(Path(__file__).with_name(nombre(mode)),mode)
 else:raise SystemExit('Indicar rama y tabla, o no indicar argumentos')
