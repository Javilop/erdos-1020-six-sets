"""Independent arithmetic replay of the KS(5,3) certificate in Open Math Agents.
Read the pinned source as text. No external code is executed.
An optional argument points at a local copy of the exact source file.
"""
from pathlib import Path
from itertools import combinations
from hashlib import sha256
from math import comb
from urllib.request import urlopen
import re,sys
url = 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/9e198d679a8fbfcbccb2a0f48dac588a5a83b695/proofs/Erdos1020.erdos_1020.R1.H2.R1.H2.R3.H3.R1.H3.R1.H1.lean'
digest='1900f4d5943c2f721326b50e6ebfc9c14a022b5523ac1f7e63e14e36276b6027'
def need(b):
    if not b:raise ValueError('check failed')

def earlier(A,B):return all(x<=y for x,y in zip(A,B))

def fit(edges):
    # Four possibly repeated 5-sets on 0..19. A 4-set denotes its extension by 19.
    deadlines=sorted(x for e in edges for x in e)
    return len(deadlines)==20 and all(i<=z for i,z in enumerate(deadlines))

def dual(text):
    L=[a+(19,) for a in combinations(range(19),4)]
    M=list(combinations(range(19),5))
    D=16384
    links=[-546*D]*len(L)
    miss=[257*D]*len(M)
    counts=[0]*3
    for line in text.splitlines():
        if line.startswith(('.shL ','.shM ')):
            mode,a,b,h=line.rstrip(',').split()
            a,b,h=map(int,(a,b,h))
            need(h>0 and min(a,b)>=0)
            if mode=='.shL':
                need(earlier(L[b],L[a]))
                coeff=links
                counts[0]+=1
            else:
                need(earlier(M[a],M[b]))
                coeff=miss
                counts[1]+=1
            coeff[a]+=h
            coeff[b]-=h
        elif line.startswith('.force '):
            match=re.fullmatch(r'\.force (\d+) (\d+) \[(.*)\] (\d+),?',line)
            need(match is not None)
            i,a,row,h=match.groups()
            i,a,h=map(int,(i,a,h))
            entries=[tuple(map(int,z)) for z in re.findall(r'\((\d+),(\d+)\)',row)]
            need(row==','.join('(%s,%s)'%g for g in entries))
            need(a>0 and h>0 and all(b>0 for j,b in entries))
            need(a+sum(b for j,b in entries)==4)
            need(fit([L[i]]*a+[M[j] for j,b in entries for _ in range(b)]))
            links[i]+=h
            for j,b in entries:miss[j]-=h
            counts[2]+=1
    free=[q for e,q in zip(L,links)if not fit([e]*4)]
    need(sum(counts)==11442 and min(free)>=0 and min(miss)>=0)
    print('counts shL, shM, force',counts,'total',sum(counts))
    print('unfixed links',len(free),'minimum residuals',min(free),min(miss))
    print('546 * |link| <= 257 * |missing|')

def rank5():
    # Kruskal-Katona on complements of triples in 19 points.
    # Enumerate 16-sets in colex order and count their 15-shadow directly.
    C=sorted(combinations(range(19),16),key=lambda a:a[::-1])
    shadows=set()
    K=comb(19,5)
    bmax=comb(19,4)-comb(16,4)
    dmax=comb(19,3)-comb(16,3)
    best=(-1,)
    for d in range(dmax+1):
        if d:shadows.update(combinations(C[d-1],15))
        b=len(shadows)
        need(b<=bmax and b*dmax>=d*bmax)
        # |F| <= K - ceil(546B/257) + 2B + d, nonincreasing for B>=b.
        best=max(best,(K-(546*b+256)//257+2*b+d,d,b))
    need(best[0]==comb(21,5)-comb(18,5)==11781)
    print('KK values checked',dmax+1,'best bound, d, b',best)

if __name__=='__main__':
    data=Path(sys.argv[1]).read_bytes() if len(sys.argv)>1 else urlopen(url,timeout=45).read()
    need(sha256(data).hexdigest()==digest)
    print('KS(5,3) sha256',digest)
    dual(data.decode())
    rank5()
