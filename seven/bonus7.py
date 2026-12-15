"""Translate a conditional table into plain rows, followed by literal membership rebates."""
from generar import *
import re
def apart(archivo):
    with gzip.open(archivo,'rt')as f:
        r,k,n,D,d,p,B,I,a,*rest=map(int,f.readline().split());s=tuple(map(int,str(p)))
        assert k==4 and n==sum(s) and D>0
        U=rest[:a];N=rest[a+1:];assert rest[a]==len(N) and (I in U or not U and B==0 and I==-1)
        V=list(words(s,r))
        P=[point(s,v)for v in V]
        fixed=[int(j in set(accumulate(s)))for j in range(1,n+1)]
        code=[packed([x*m for x,m in zip(a,fixed)])for a,b in P]
        assert len(set(code))==len(V)
        perm={}
        names=sorted([(j,'(.one ⟨%d,%d⟩ 0 0)'%(packed(a),packed(b)))for j,(a,b)in enumerate(P)],key=lambda p:code[p[0]])
        tree=table(names,0,len(V),perm)
        W=[1<<sum(b==2 and t==1 for b,t in zip(s,v))for v in V]
        inter=[any(v[:3])for v in V]
        need=[D*w for w in W]
        rows=[]
        y=0
        def emit(w,t,u):
            nonlocal y
            assert w>0
            a=[perm[x]for x in u]
            need[u[0]]-=w
            if t==0:
                need[u[1]]+=w
                row='ord',[w,*a]
            else:
                y+=w*(len(u)-1)
                for j in u[1:]:need[j]-=w
                if t<=3:row='two',[w,t,*a]
                elif t in (4,5,7,8,9):
                    if t in (5,9):a[0],a[1]=a[1],a[0]
                    if t==7:a=[a[2],*a[:2]]
                    row='three',[w,*a]
                else:row='four',[w,*a,*coupling(P,u)]
            rows.append(row)
        for l in f:
            w,t,*u=map(int,l.split())
            if t==0 and inter[u[0]]:u=u[::-1]
            if t>6:
                u.append(U[(t-7)//4])
                t=7+(t-7)%4
            emit(w,t,u)
        original=len(rows)
    def before(i,j):
        return all(a>=b for a,b in zip(P[i][0],P[j][0]))and all(a>=b for a,b in zip(P[i][1],P[j][1]))
    def zero(i):return all(4*a<=k for k,a in enumerate(P[i][1],1))
    uf=set(U);nf=set(N)
    plus='Plus' in Path(archivo).name
    stop=[sum(t>=r+1+3*j for j in range(r)) for t in range(n)]
    extra=[]
    for i,zz in enumerate(need):
        if i in uf|nf:continue
        if inter[i]:
            if zz<0:
                j=next(j for j in U if before(i,j))
                emit(-zz,0,[j,i])
        elif zz>0 and not zero(i):
            for j in N:
                if before(j,i):
                    emit(zz,0,[i,j]);break
            else:
                pair=next(((j,t)for j in U for t in (1,2,3)if
                    all(t*a+(4-t)*b<=k for k,(a,b)in enumerate(zip(P[i][1],P[j][1]),1))),None)
                if pair:
                    j,t=pair
                    emit(zz,t,[i,j])
                else:
                    assert plus and all(x<=s for x,s in zip(P[i][1],stop))
                    extra.append(i)
    # Cover all extra zeros using the undominated cells and order rows.
    first=[]
    for i in sorted(extra,key=lambda x:-sum(P[x][1])):
        for j in first:
            if before(j,i):
                emit(need[i],0,[i,j])
                break
        else:first.append(i)
    ops=[];assum=[]
    for b,keys in enumerate([U,N]):
        for j in keys:
            assert P[j][0]==P[j][1]
            z=packed(P[j][0])
            nm=f'{"u"if not b else "v"}{j}'
            val=max(0,need[j] if b else -need[j])
            if not val:continue
            if not b:
                y-=val;need[j]+=val
                assert y>=0
            else:need[j]-=val
            op='∉' if b else '∈'
            assum.append(f'({nm} : face {n} {z} {op} F)')
            ops.append((b,nm,perm[j],val))
    if first:
        assum.append(f'(late : face {n} {packed(stop)} ∉ F)')
        for j in first:
            ops.append((2,'late',perm[j],need[j]))
            need[j]=0
    left=y+sum(max(0,z)for i,z in enumerate(need)if not zero(i))
    target=comb(n,r)-comb(n-3,r)-(B//D+1 if U else 0)
    assert (left<D*(target+1) if U else left<=D*target),(left,D*target,target)
    print(archivo,n,r,'extra',len(rows)-original,'ops',len(ops),'target',target,'slack',D*(target+1)-left,flush=True)
    return n,r,packed(fixed),D,target,tree,rows,ops,assum
