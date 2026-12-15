"""Exact finite checks for the reading note on arXiv:1402.1505v4.
One-based vertices, as in that manuscript. No assertion about priority.
"""
from fractions import Fraction as Q
from math import comb

def require(test):
    if not test: raise ArithmeticError("check failed")

def candidates(n, k, ell):
    return [sum(comb(ell*i-1,j)*comb(n-ell*i+1,k-j) for j in range(i,k+1))
            for i in range(1,k+1)]

def prefix(x,a):
    return sum(j<=a for j in x)

def test():
    for k,ell,value in [(6,4,102487),(7,4,902980),(9,3,3782350),(8,3,591261),(5,4,11781)]:
        n = ell*k+1
        counts = candidates(n,k,ell)
        require(max(counts)==value)
        print((ell,n,k),counts)
    n,k,ell = 25,6,4
    rows = [set(range(i,k*ell+1,ell)) for i in range(1,ell+1)]
    require(len(set.union(*rows))==k*ell)
    require(all(len(s)==k for s in rows))
    a=7
    m,p=divmod(a,ell)
    psi=Q(m,a)
    require(psi==Q(1,7))
    evaluations = [Q(prefix(s,a),a) for s in rows]
    require(min(evaluations)==psi)
    delta=psi-Q(1,10**6)
    require(all(w>delta for w in evaluations))
    print("a = 7, psi =",psi,"values",*[str(v)for v in evaluations])
    print("admitted at delta below psi",sum(v>delta for v in evaluations))
    # Two distinct active constraints meeting both normalizations.
    d=Q(1,5)
    A={1,8,12,16,20,24}
    B={4,5,12,16,20,24}
    for x in A,B:
        require(len(x)==k)
        print(sorted(x),"gaps",*[str(Q(prefix(x,i),i)-d)for i in [3,7]])
    require(1 in A and 3 not in A and 4 in B and 7 not in B)
    require(Q(prefix(A,7),7)-d == -Q(2,35))
    require(Q(prefix(B,3),3)-d == -Q(1,5))
    require(Q(prefix(A,3),3)>d and Q(prefix(B,7),7)>d)
    require(1-n*d/k>0)
    # No single prefix can separate the two marked HM members from the last row.
    E=set(range(4,10))
    Y={2,21,22,23,24,25}
    X=rows[-1]
    require(X=={4,8,12,16,20,24})
    for a in range(1,n+1):
        require(min(prefix(s,a) for s in (E,Y))<=prefix(X,a))
    print("prefixes checked",n)

if __name__=="__main__":test()
