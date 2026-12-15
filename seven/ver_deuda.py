"""Verificación entera de cotas en 29 puntos mediante suma de pérdidas. Solo biblioteca estándar."""
from itertools import accumulate
from math import comb
from hashlib import sha256
import sys,gzip
def requerir(v):
    if not v:raise ValueError('certificado no válido')

def perfiles(s,r):
    def visita(i,f,t):
        if i==len(s):
            if f==0:yield tuple(t)
            return
        for a in range(max(0,f-suma[i+1]),min(s[i],f)+1):
            t.append(a)
            yield from visita(i+1,f-a,t)
            t.pop()
    suma=[sum(s[i:]) for i in range(len(s)+1)]
    return list(visita(0,r,[]))

# Al intercambiar columnas de un par, la ocupación inicial producida por
# conjuntos que toman un solo punto pasa de a a w-a.
def cabe(s,perfiles,repeticiones):
    holgura=0
    for b,col in zip(s,zip(*perfiles)):
        if b==1:
            holgura+=1-sum(p for t,p in zip(col,repeticiones)if t)
        else:
            f=w=0
            posibles=1
            for t,p in zip(col,repeticiones):
                if t==2:f+=p
                if t==1:
                    w+=p
                    posibles|=posibles<<p
            tope=holgura+1-f
            if tope<w and not any((posibles>>a)&1 for a in range(w-tope,tope+1)):return False
            holgura+=2-2*f-w
        if holgura<0:return False
    return True

def leer(nombre,r,ver=True):
    if ver:print('sha256',sha256(open(nombre,'rb').read()).hexdigest())
    with gzip.open(nombre,'rt',encoding='ascii')as f:
        rank,k,n,D,d,p=f.readline().split()
        rank,k,n,D,d=map(int,(rank,k,n,D,d));s=tuple(map(int,p))
        requerir(r==rank and k==4 and n==4*r+1==sum(s) and r==7 and d<=0 and D>0)
        requerir(set(s)<={1,2}and s[:3]==(1,1,1))
        V=perfiles(s,r)
        W=[1<<sum(b==2 and t==1 for b,t in zip(s,v))for v in V]
        interior=[any(v[:3])for v in V]
        fijos=[cabe(s,[v],[4])for v in V]
        C=[w*D if a else -w*D for a,w in zip(interior,W)]
        objetivo=comb(n,r)-comb(n-3,r)
        requerir(sum(W)==comb(n,r)and sum(w for w,i in zip(W,interior)if i)==objetivo)
        tipos=[0]*7
        rep=[(),(1,3),(2,2),(3,1),(2,1,1),(1,2,1),(1,1,1,1)]
        for idx,line in enumerate(f,2):
            h,t,*a=map(int,line.split())
            requerir(0<=t<len(tipos)and h>0 and all(0<=e<len(V)for e in a))
            tipos[t]+=1
            if not t:
                requerir(len(a)==2 and interior[a[0]]==interior[a[1]])
                u,v=a if interior[a[0]]else a[::-1]
                requerir(all(b>=c for b,c in zip(accumulate(V[u]),accumulate(V[v]))))
            else:
                requerir(len(a)==len(rep[t])and not interior[a[0]]and all(interior[b]for b in a[1:]))
                if not cabe(s,[V[i]for i in a],rep[t]):raise ValueError(('prefijo',idx,a,t))
            C[a[0]]+=h
            for u in a[1:]:C[u]-=h
        requerir(not any(t and u for t,u in zip(fijos,interior)))
        libres=[(c,w)for c,w,t in zip(C,W,fijos)if not t]
        error=sum(max(0,-c) for c,w in libres)
        requerir(error==-d)
        if ver:
            print('r',r,'n',n,'objetivo',objetivo,'perfiles',len(V),'fijos',sum(fijos),'conjuntos',sum(W),'fijos reales',sum(w for w,t in zip(W,fijos)if t))
            print('filas',tipos,sum(tipos),'pérdida',error,'escala',D,'cota',objetivo+error//D,'certificado válido')
if __name__=='__main__':leer(sys.argv[2],int(sys.argv[1]))
