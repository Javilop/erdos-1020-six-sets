from generar import *
import re

def output(r,limit=300,depth=0,width=16,cap=180,per=0):
    n,r,m,D,B,tree,rows=data(r)
    head='\nnamespace Four\nset_option maxHeartbeats 0\nset_option maxRecDepth 90000\nset_option Elab.async false\nset_option exponentiation.threshold 16384\n'
    out=[]
    emit=out.append
    ident=f'Caso{r}'
    batch=0
    def flush(last=False):
        nonlocal batch
        batch+=1
        doc='import '+('Sectores\nimport ViaRapida'if batch==1 else ident+'_'+str(batch-1))+'\n'+head+'\n'.join(out)+'\nend Four\n'
        name=ident+(''if last else '_'+str(batch))
        (src/(name+'.lean')).write_text(doc)
        print(name,len(doc),flush=True)
        out.clear()
    points=[(int(l),int(h))for l,h in re.findall(r'\(.one ⟨(\d+),(\d+)⟩',tree)]
    N=len(points)
    assert 1<=width<=64 and n<=32
    addr={}
    def index(l,r,w=1,k=0):
        if r==l+1:addr[k]=l;return
        j=(l+r)//2
        index(l,j,w*2,k)
        index(j,r,w*2,k+w)
    index(0,N)
    pval=[a+(b<<192)for a,b in points]
    assert all(0<=a<=b<2**192 for a,b in points)
    wt=[1<<((h-l).bit_count()) for l,h in points]
    void=[all(4*((h>>(6*j))%64)<=j+1 for j in range(n))for l,h in points]
    keys=[sum(((a>>(6*i))%64)<<(6*i)for i in range(n)if ((m>>(6*i))%64)) for a,b in points]
    assert all(x<y for x,y in zip(keys,keys[1:]))
    v=[[0,0]for _ in points]
    def pack(a,b,f,ns):
        return hex(sum(f(i)<<(ns*(i-a)) for i in range(a,b)))
    def getV(i):
        assert 0<=v[i][0]<2**48 and 0<=v[i][1]<2**48
        return v[i][0]+(v[i][1]<<48)
    labels={}
    def build(l,h,k):
        if h-l<=width:
            nm=f'pos{r}_{l}'
            if k==0:emit(f'def {nm} : ℕ := '+pack(l,h,lambda i:pval[i],384))
            z=pack(l,h,getV,96)
            return f'(address {h-l} {nm} {z})'
        j=(l+h)//2
        return '(.fork '+build(l,j,k)+' '+build(j,h,k)+')'
    def at(k,l,h,last):
        if h-l>cap:
            j=(l+h)//2
            x,left=at(k,l,j,last)
            y,right=at(k,j,h,last)
            op='attach'if last else 'readyPair'
            return '(.fork '+x+' '+y+')',f'({op} {left} {right})'if not k or last else ''
        name=f'sh{r}_{l}_{k}'
        term=build(l,h,k)
        if l not in labels or labels[l][0]!=term:
            emit('def '+name+' : Sheet := '+term)
            labels[l]=(term,name)
        else:name=labels[l][1]
        if k==0:
            pf=f'good{r}_{l}'
            emit(f'lemma {pf} : beforeRun {n} {r} {m} ⟨{name},0⟩ = true := by decide +kernel')
        elif last:
            pf=f'end{r}_{l}'
            charge=sum(max(0,D*wt[i]+v[i][1]-v[i][0]) for i in range(l,h)if not void[i])
            emit(f'lemma {pf} : describe {n} {m} {D} {name} = ⟨true,{keys[l]},{keys[h-1]},{sum(wt[l:h])},{charge}⟩ := by rfl')
        else:pf=''
        return name,pf
    table0,pr=at(0,0,N,False)
    name=f'init{r}'
    emit(f'def {name} : State := ⟨{table0},0⟩')
    emit(f'lemma st{r} : beforeRun {n} {r} {m} {name} = true := {pr}')
    if per:flush()
    steps=[]
    cost=0
    count=(len(rows)+limit-1)//limit
    for i,start in enumerate(range(0,len(rows),limit),1):
        rs=rows[start:start+limit]
        for tag,w in rs:
            H=w[0]
            if tag=='ord':
                v[addr[w[1]]][0]+=H
                v[addr[w[2]]][1]+=H
            else:
                ids=w[2:]if tag=='two'else w[1:4]if tag=='three'else w[1:5]
                for ix in ids:v[addr[ix]][0]+=H
                cost+=H*(len(ids)-1)
        new=f's{r}_{i}'
        rl=f'b{r}_{i}'
        tbl,res=at(i,0,N,i==count)
        emit(f'def {new} : State := ⟨{tbl},{cost}⟩')
        emit(f'def {rl} : List Row := [\n  '+',\n  '.join(map(atom,rs))+']')
        emit(f'lemma step{r}_{i} : runQuick {n} {rl} {name} = some {new} := by rfl')
        steps.append(f"  have h{i} := runQuick_sound (by decide) (by decide) G h{i-1} {rl} step{r}_{i}")
        name=new
        if depth==i:break
        if per and i%per==0 and i!=count:flush()
    else:
        emit(f'lemma last{r} : afterRun {n} {r} {m} {D} {B} {name} = true := by\n  apply endReport {res}\n  decide +kernel')
        emit(f'theorem upper{r} : Claim {n} {r} {B} := by\n  apply close (by decide)\n  intro F G\n  have h0 := beginProof F st{r}')
        for s in steps:emit(s)
        emit(f'  exact finalBound G h{i} (by decide) last{r}\n\n#print axioms upper{r}')
    flush(True)

if __name__=='__main__':output(*map(int,sys.argv[1:]))
