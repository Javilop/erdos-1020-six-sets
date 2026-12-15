#!/usr/bin/env python3
"""Independent finite checks of the concrete examples. This does not prove exhaustiveness.
No proof, certificate or function from the other programs is imported.
"""
from collections import Counter
from itertools import combinations, permutations, product, combinations_with_replacement
from math import comb as C, factorial as fac, prod
from fractions import Fraction

def require(test, *msg):
    if not test:
        raise RuntimeError(msg)

def check_orbits(r,n,name,sizes,accept):
    sizes=tuple(sizes)
    blocks=[]
    a=0
    for b in sizes:
        blocks.append(((1<<b)-1)<<a)
        a+=b
    require(a==n,n,name)
    hist=Counter()
    for points in combinations(range(n),r):
        m=sum(1<<p for p in points)
        if accept(m):
            hist[tuple((m&block).bit_count() for block in blocks)]+=1
    # Certify completeness of the point profiles by literal enumeration.
    require(all(v==prod(C(b,u) for b,u in zip(sizes,p)) for p,v in hist.items()),'incomplete orbit')
    idx=range(len(sizes))
    def fit(lst):
        return all(sum(v)<=b for v,b in zip(zip(*lst),sizes))
    # Given the complete orbits, componentwise addition decides disjoint realizability.
    require(any(fit(p) for p in combinations_with_replacement(hist,3)),name,'nu<3')
    require(not any(fit(p) for p in combinations_with_replacement(hist,4)),name,'nu>3')
    all_three=[v for v in product(*(range(min(t,3)+1) for t in sizes)) if sum(v)==3]
    outside={}
    for t in all_three:
        # Count sets avoiding each type of triple after removing its three points.
        outside[t]=sum(prod(C(b-h,u) for u,h,b in zip(p,t,sizes)) for p in hist)
    avoid=min(outside.values())
    require((avoid==0)==(name=='star'),name,'cover test')
    # Distinct point roles: every cross-role transposition changes some member.
    # This implies the full automorphism group can only permute role blocks as wholes.
    for i,j in combinations(idx,2):
        def changes(i,j):
            for p in hist:
                if p[i] and p[j]<sizes[j]:
                    z=list(p)
                    z[i]-=1
                    z[j]+=1
                    if tuple(z) not in hist:
                        return True
            return False
        require(changes(i,j) or changes(j,i),('mergeable roles',name,i,j))
    sym=0
    for perm in permutations(idx):
        if tuple(sizes[i] for i in perm)==sizes and all(tuple(p[i] for i in perm) in hist for p in hist):
            sym+=1
    aut=sym*prod(fac(t) for t in sizes)
    require(aut>0 and fac(n)%aut==0,"orbit-stabilizer")
    return sum(hist.values()),avoid,fac(n)//aut,len(hist)

def check_size(n,r):
    models={}
    def add(name,sizes,accept):
        models[name]=check_orbits(r,n,name,sizes,accept)
    add('star',[3,n-3],lambda m:bool(m & 7))
    for k in range(2,r+1):
        m0=(1<<(4*k-1))-1
        add('A'+str(k),[4*k-1,n-4*k+1],lambda m: (m & m0).bit_count()>=k)
    E=((1<<r)-1)<<3
    add('HM',[2,1,r,n-3-r],lambda m: m&3 or m==E or (m&4 and m&E))
    if r==3:
        add('HM2',[2,3,n-5],lambda m:m&3 or (m&28).bit_count()>=2)
    B=models['star'][0]
    K=models['A'+str(r)][0]
    require(B==C(n,r)-C(n-3,r) and K==C(4*r-1,r),'ordinary sizes')
    require(models['HM'][0]==B-C(n-3-r,r-1)+1,'HM size')
    best=max(v[0] for v in models.values())
    require(best==(K if n==4*r else B),'ordinary regime')
    restricted=max(v[0] for k,v in models.items() if k!='star')
    wins=sorted(k for k,v in models.items() if k!='star' and v[0]==restricted)
    transition={3:16,4:20,5:23,6:26}[r]
    expected=['A'+str(r)] if n<=4*r+1 else (['A2'] if n<transition else
        (['HM','HM2'] if r==3 else ['HM']))
    require(wins==expected,(n,r,wins,expected))
    count=sum(models[k][2] for k in wins)
    expected_count=(C(n,4*r-1) if n<=4*r+1 else (C(n,7) if n<transition else
        C(n,2)*((n-2)*C(n-3,r)+(C(n-2,3) if r==3 else 0))))
    require(count==expected_count,(r,n,count,expected_count))
    require(models['star'][2]==C(n,3),'ordinary count')
    if r==3:
        # The two candidate automorphism partitions have different sizes.
        require(sorted((2,1,r,n-r-3))!=sorted((2,3,n-5)), 'HM types')
    ratio=Fraction(0)
    if n==4*r+1:
        excess=models['A'+str(r)][1]
        ratio=Fraction(B-K+2*excess,B-K)
        require(ratio=={3:Fraction(113),4:Fraction(502,7),
                        5:Fraction(2963,51),6:Fraction(3953,77)}[r],'sharp example')
    print(n,r,best,restricted,','.join(wins),count,ratio or '-',flush=True)
    return (best,restricted,count, len(models),len(models)*C(n,r))

def main():
    print('n r ordinary restricted winning-models labelled-count sharp-example')
    tests={}
    for r in range(3,7):
        for n in range(4*r,{3:18,4:22,5:25,6:28}[r]):
            tests[n,r]=check_size(n,r)
    for (n,r), (res,count) in {(16,3):(230,524160),(22,5):(13776,170544),
           (23,5):(16781,82372752),(25,6):(100947,300),(26,6):(123096,787386600)}.items():
        require(tests[n,r][1:3]==(res,count),'numerical corollary',n,r)
    require(tests[25,6][0]==102487 and tests[26,6][0]==129283,'six')
    require(tests[25,6][2]*tests[25,6][1]==30284100,'one missing')
    print('Candidate examples:',sum(t[3] for t in tests.values()),
          'subset membership tests:',sum(t[4] for t in tests.values()),'OK')
if __name__=='__main__':main()
