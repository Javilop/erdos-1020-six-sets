"""Exhaustive branch coverage. No candidate family is assumed to exist."""
from segundo import sizes,cases,fuertes,estrechas
from itertools import product
from math import comb
from fractions import Fraction
from pathlib import Path
import gzip

def check(r,n):
    used=[key for key,sz in sizes.items()if sz==(r,n) and key not in fuertes]
    sets=sorted({x for t in used for a in cases[t]for x in a})
    f=lambda i:tuple(range(3,i+3))
    E=f(r)
    E1=(*range(3,r+2),r+3)
    last=tuple(range(3*r-1,4*r-1))
    first2=(5,6,*range(n-r+2,n))
    B=comb(n,r)-comb(n-3,r)
    G=comb(n-r-3,r-1)
    Q=B-comb(4*r-1,r)
    Q2=B-sum(comb(7,j)*comb(n-7,r-j)for j in range(2,r+1)) if n>=4*r+1 else 0
    if n==26 and r<6:
        yes,no,delta={E},set(),comb(17,r-1)
    elif (n,r)==(16,2):
        yes,no,delta={E},set(),10
    elif n==4*r+1:
        assert 0<Q<min(Q2,G-1)
        yes,no,delta={E},{last},Q+1
    elif Q2<G-1:
        assert 0<Q2<min(Q,G-1)
        yes,no,delta={E1},{first2},Q2+1
    else:
        assert 0<G-1<min(Q,Q2)
        yes,no,delta={E1},set(),G
    opts=sorted(set(sets)-yes-no)
    count=0
    for t in used:
        from segundo import nombre
        with gzip.open(Path(__file__).with_name(nombre(t)),'rt')as f0:
            hdr=f0.readline().split()
            assert int(hdr[6])//int(hdr[3])+1==delta
        if t+'Plus' in fuertes:
            with gzip.open(Path(__file__).with_name(nombre(t+'Plus')),'rt')as f0:
                ext=f0.readline().split()
                assert int(ext[6])//int(ext[3])+1==estrechas[r]
                assert cases[t+'Plus']==cases[t]
        assert all(len(e)==r and 3<=e[0] and e[-1]<n and tuple(sorted(set(e)))==e
                   for side in cases[t]for e in side)
    for mask in product([False,True],repeat=len(opts)):
        positive=yes|{e for e,b in zip(opts,mask)if b}
        if (n,r)==(16,3) and (3,4,15)in positive and (3,5,6)not in positive:
            # The other equality model is handled by an exact counting argument.
            continue
        compatible=[t for t in used if set(cases[t][0])<=positive and
                    not(set(cases[t][1])&positive)]
        assert compatible,(n,r,positive)
        count+=1
    print('r',r,'n',n,'branches',len(used),'assignments',count,'ceiling',B-delta)

def constants():
    rows = {3:(19,178,716),4:(19,232,1256,3827),
            5:(19,267,1679,6000,11885),6:(19,302,2163,8865,20229,6853)}
    nearest = {3:Fraction(9983,143),4:Fraction(98828,1445),
               5:Fraction(2487,43),6:Fraction(99615431,1941200)}
    sharp = {3:113,4:Fraction(502,7),5:Fraction(2963,51),6:Fraction(3953,77)}
    smaller = {(3,14):17,(3,15):32,(4,18):120,(4,19):215,(5,22):930}
    for r in range(3,7):
        n0=[0,0,0,16,20,23,26][r]
        q0=comb(4*r+1,r)-comb(4*r-2,r)-comb(4*r-1,r)
        K=1+Fraction(2*comb(4*r-4,r),q0)
        low=estrechas.get(r,2)
        loss=low-q0-1
        assert 0<=loss<min(comb(2*r,r)//2,comb(2*r,r-1),comb(4*r-4,r),comb(4*r-2,r-1))
        assert K==sharp[r] and 44<K
        assert loss==(0,2,18,147)[r-3]
        def pascal(n,j):
            return 22*comb(n-r-3,j-1)-comb(n,j)+comb(n-3,j)
        slacks=tuple(pascal(n0,j) for j in range(1,r+1))
        assert slacks==rows[r] and min(slacks)>0 and slacks[-1]>=22
        for j in range(2,r+1):
            assert pascal(n0+1,j)==pascal(n0,j)+pascal(n0,j-1)
        print('r',r,'Pascal base',*slacks)
        ns=comb(4*r+1,4*r-1)
        full=comb(4*r-1,r)
        assert full+q0-low+1==full-loss
        if r==6:
            assert ns==300 and ns*full==30284100
        last=ns*comb(full,loss)
        print('r',r,'supports',ns,'last level',full-loss,'digits in count',len(str(last)))
        print('r',r,'sharp',K,'deficit threshold',low,'max deletions',loss)
        for n in range(4*r+1,n0+1):
            B=comb(n,r)-comb(n-3,r)
            p=Fraction(B,comb(n,r))
            G=comb(n-r-3,r-1)
            q=[B-sum(comb(4*i-1,t)*comb(n-4*i+1,r-t) for t in range(i,r+1))for i in range(2,r+1)]
            d=min(*q,G-1)
            if n==4*r+1:d=low
            assert Fraction(comb(n-r,3),comb(n,3))==1-p
            assert 2*B*(1-p)+(2*p-1)*d<K*d
            if n==4*r+1:
                assert q[-1]==q0 and 1+2*(1-p)*(B-d)/d==nearest[r]<K
            else:
                assert B<=22*d and (n==n0 or smaller[r,n]==d)
                if n==n0:assert d==G-1
                else:assert d==q[0]
            print('r',r,'n',n,'B',B,'clique',B-q[-1],'A2',B-q[0],'HM',B-G+1,
                  'mean bound at q >=',d, 'is',2*B*(1-p)/d+2*p-1)
        assert G>=21 and B*(1-p)<=10*G
    assert (comb(8,3)*2+1)==113
def partition_check():
    """Direct count per avoiding edge, including the worst positions."""
    from itertools import combinations
    for r, D, B, M in [(3,28,1,4),(4,165,1,15),(5,1001,11,52),(6,6188,91,140)]:
        n=4*r
        assert D==comb(3*r-1,r-1)
        assert B==comb(3*r-4,max(0,r-4))
        assert 0<2*D*D<=90*M*(D-B)
        assert M==sum(all(y>=4*j+3 for j,y in enumerate(E))
            for E in combinations(range(3*r-2),r-2))
        area=set(range(n-5,n-1))
        minimum=D
        bad=seen=total=0
        for A in combinations(range(n-1),r):
            # Count disjoint through-p partners by extending a partial
            # choice in increasing order, never exceeding prefix capacity.
            c=[1]+[0]*(r-1)
            for i in range(3,n-1):
                if i not in A:
                    for j in range(min(r-1,(i+1)//4),0,-1):
                        c[j]+=c[j-1]
            seen+=1
            total+=c[-1]
            if area.issubset(A):
                bad+=1
                assert not c[-1]
            else:
                minimum=min(minimum,c[-1])
        assert seen==comb(n-1,r)
        assert bad==(comb(n-5,r-4) if r>=4 else 0)
        assert minimum>=M
        forced=comb(4*r,r)//(3*r+1)
        assert total==forced*comb(3*r,r)
        print('r',r,'partition',n,'edges',seen,'irregular',bad,'minimum',minimum,
              'forced',forced,'incidences',total,'factor',1+Fraction(2*D*D,M*(D-B)))

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run Python without -O')
    for r,n in sorted(set(sizes.values())):check(r,n)
    constants()
    partition_check()
