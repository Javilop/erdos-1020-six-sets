from generar import *
import re
def chunked(r,limit=250,depth=0,mode=0):
    n,r,m,D,B,tree,rows=data(r)
    head='import Carga\n\nnamespace Four\nset_option maxHeartbeats 0\nset_option maxRecDepth 90000\nset_option Elab.async false\n'
    out=head+f'\ndef init{r} : State := ⟨{tree},0⟩\n\n'
    out+=f'lemma st{r} : beforeRun {n} {r} {m} init{r} = true := by decide +kernel\n\n'
    leaves=[]
    def record(t,u):
        if t=='.one':
            j=len(leaves);leaves.append((u[0],u[1]))
            return j
        return u
    def parseTree(x,pos=0):
        if x.startswith('(.one',pos):
            end=x.index(')',pos+1)+1
            j=len(leaves)
            leaves.append(x[pos:end][:-5])
            return j,end
        assert x.startswith('(.fork ',pos)
        a,pos=parseTree(x,pos+7)
        b,pos=parseTree(x,pos+1)
        return (a,b),pos+1
    root,pos=parseTree(tree)
    assert pos==len(tree)
    vals=[[0,0] for l in leaves]
    def getAddr(x):
        a=root
        while type(a)!=int:
            a=a[x%2]
            x//=2
        return a
    const=0
    def snapshot(root):
        if type(root)==int:return leaves[root]+' %d %d)'%tuple(vals[root])
        return '(.fork '+snapshot(root[0])+' '+snapshot(root[1])+')'
    assert snapshot(root)==tree
    name=f'init{r}'
    i=0
    proofs=[]
    for start in range(0,len(rows),limit):
        i+=1
        rs=rows[start:start+limit]
        for tag,w in rs:
            H=w[0]
            if tag=='ord':
                vals[getAddr(w[1])][0]+=H
                vals[getAddr(w[2])][1]+=H
            else:
                ids=w[2:]if tag=='two'else w[1:4]if tag=='three'else w[1:5]
                for ix in ids:vals[getAddr(ix)][0]+=H
                const+=H*(len(ids)-1)
        new=f's{r}_{i}'
        rl=f'b{r}_{i}'
        out+=f'def {rl} : List Row := [\n  '+',\n  '.join(map(atom,rs))+']\n\n'
        out+=f'def {new} : State := ⟨{snapshot(root)},{const}⟩\n\n'
        out+=f'lemma step{r}_{i} : runRows {n} {rl} {name} = some {new} := by rfl\n\n'
        proofs.append(f"  have h{i} := runRows_sound G h{i-1} {rl} step{r}_{i}")
        name=new
        if depth==i:break
    else:
        out+=f'lemma last{r} : afterRun {n} {r} {m} {D} {B} {name} = true := by decide +kernel\n'
        out+=f'theorem upper{r} : Claim {n} {r} {B} := by\n  apply close (by decide)\n  intro F G\n  have h0 := beginProof F st{r}\n'
        out+='\n'.join(proofs)+f'\n  exact finalBound G h{i} (by decide) last{r}\n\n#print axioms upper{r}\n'
    out+='end Four\n'
    (src/f'Clases{r}.lean').write_text(out)
    print(r,n,B,len(rows),len(out),flush=True)
if __name__=='__main__':chunked(*map(int,sys.argv[1:]))
