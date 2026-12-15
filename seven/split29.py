"""Emit an independently buildable Lean proof from an integer certificate.

The Python program performs no trusted step. The kernel checks the initial
table, all changes of the ledger, the final sums and the claimed implication.
Files named Ledger contain definitions. Walk files check their transitions.
Different walks can be compiled concurrently, with no cycle of imports.
"""
from pathlib import Path
import gzip,hashlib,sys,json
from math import comb
from grid import N,R,mask,S,W,cap,block,sub,join,write,grid,positions
from generar import atom
from bonus7 import apart
import grid as g

def write(root,mod,imports,body):
    return g.write(root,prefix+mod,imports,body)

def row_ids(tag,w):
    if tag=='ord':return w[1:3]
    if tag=='two':return w[2:]
    if tag=='three':return w[1:4]
    if tag=='four':return w[1:5]
    raise ValueError(tag)

def load_rows(src):
    n,r,m,D,B,tree,rows,ops,assum=apart(src)
    assert (n,r,m)==(N,R,mask)
    index={}
    def rec(l,h,k=0,p=1):
        if h-l==1:index[k]=l;return
        j=(l+h)//2
        rec(l,j,k,p*2);rec(j,h,k+p,p*2)
    rec(0,133167)
    def score(a):
        tag,w=a
        z=tuple(index[v]for v in row_ids(tag,w))
        lo,hi=min(z),max(z)
        if tag=='ord':return (3,z[0],z[1])
        if tag=='two':return (2,lo//256,hi//256,lo,hi)
        return (int(tag=='four'),lo//256,hi//256,lo,hi,z)
    rows.sort(key=score)
    return rows,index,D,B,ops,assum

def ndef(name,ty,body):
    return 'noncomputable def '+name+' : '+ty+' := '+body

class Sheets:
    def __init__(self):
        self.size=133167
        self.v=[0]*self.size
        self.w=[0]*self.size
        self.cost=0
        self.block=block(0,self.size,5)
        self.names={a:'a'+str(a)for a,b in sub(0,self.size,cap)}
        self.roots=['zero'+str(i)for i in range(len(self.block))]
        self.paths=[0]*self.size
        for a,b in sub(0,self.size,cap):self.paths[a:b]=[a]*(b-a)
        self.level={a:j for j,(l,h)in enumerate(self.block)for a,b in sub(l,h,cap)}
        self.length={a:b for a,b in sub(0,self.size,cap)}
        self.highest=0
        self.units=0
    def step(self,rs,idx,step,out,change=()):
        ds=set(self.paths[j]for j in change)
        for tag,w in rs:
            H=w[0]
            assert H>0
            loc=[idx[x]for x in row_ids(tag,w)]
            for j in loc:ds.add(self.paths[j])
            if tag=='ord':
                self.v[loc[0]]+=H
                self.w[loc[1]]+=H
            else:
                for j in loc:self.v[j]+=H
                self.cost+=H*(len(loc)-1)
        self.highest=max(self.highest,len(ds));self.units+=len(ds)
        for a in sorted(ds):
            b=self.length[a]
            pieces=[]
            for e,f in sub(a,b,W):
                z=sum((self.v[j]+(self.w[j]<<48))<<(96*(j-e))for j in range(e,f))
                pieces.append(f'(address {f-e} p{e} {hex(z)})')
            nm=f'c{a}_{step}'
            out.append(ndef(nm,'Sheet',join(pieces,'.fork')))
            self.names[a]=nm
        for i in sorted({self.level[a]for a in ds}):
            l,h=self.block[i]
            nm=f'r{i}_{step}'
            out.append(ndef(nm,'Sheet',join([self.names[a]for a,b in sub(l,h,cap)],'.fork')))
            self.roots[i]=nm
        name='s'+str(step)
        out.append(ndef(name,'State','⟨'+join(self.roots,'.fork')+','+str(self.cost)+'⟩'))
        return name

def walks(root,rows,index,ledger,limit=300,per=5,early=0):
    parent='GridStart'; joins=[]; checks=[]; state='start'; serial=0
    for batch,s0 in enumerate(range(0,len(rows),limit*per),1):
        defs=[]; proof=[]; steps=[]
        before=state
        for count,i in enumerate(range(s0,min(s0+limit*per,len(rows)),limit),1):
            serial+=1
            rs=rows[i:i+limit]
            name=ledger.step(rs,index,serial,defs)
            rl=f'b{serial}'
            proof.append(ndef(rl,'List Row','[\n  '+',\n  '.join(map(atom,rs))+']'))
            proof.append(f'lemma t{serial} : runQuick 29 {rl} {state} = some {name} := by rfl')
            steps.append(f'  have h{count} := runQuick_sound (by decide) (by decide) G h{count-1} {rl} t{serial}')
            state=name
        parent=write(root,'Ledger'+str(batch),[parent],defs)
        proof.extend([f'theorem walk{batch} {{F : Family 29}} (G : Game F 7)',
                      f'    (h0 : Bounded F 7 {mask} {before}) : Bounded F 7 {mask} {state} := by',
                      *steps,'  exact h'+str(count)])
        checks.append(write(root,'Walk'+str(batch),[parent],proof))
        joins.append(f'  have h{batch} := walk{batch} G h{batch-1}')
        if batch==early:break
    assert max(max(ledger.v),max(ledger.w))<2**48
    return parent,checks,joins,state

def final(root,L,idx,D,B,ops,assum,pr,checks,joins,state):
    coords=positions(); weight=[];charge=[]
    strict=(B==902980)
    affected=[];endpass=[]
    step=len(joins); current=state
    for b,nm,ix,H in ops:
        assert b in (0,1)
        j=idx[ix]
        affected.append(j)
        if b:
            L.v[j]+=H
            endpass.append(f'  have h{step+1} := h{step}.absent (i:={ix}) (h:={H}) {nm} (by rfl)')
            current=f'(cancel {current} {ix} {H})'
        else:
            assert H<=L.cost
            L.w[j]+=H
            L.cost-=H
            endpass.append(f'  have h{step+1} := h{step}.present (i:={ix}) (h:={H}) {nm} (by rfl) (by decide +kernel)')
            current=f'(award {current} {ix} {H})'
        step+=1
    assert ops
    if strict:
        j=next(i for i,c in enumerate(coords)if c[-1]==46166)
        ix=next(k for k,v in idx.items()if v==j)
        first=coords[j][2]
        affected.append(j)
        L.w[j]+=1
        current=f'(witnessDebit {current} {ix})'
    assert max(max(L.v),max(L.w))<2**48
    body=[]
    final_state=L.step([],idx,'Last',body,affected)
    assert final_state=='sLast'
    body.append(f'lemma receipt : {current} = {final_state} := by rfl')
    pr=write(root,'Adjustment',[pr,'MargenTestigo'],body)
    for i,(_,a,b,_)in enumerate(coords):
        wt=1<<(b-a).bit_count()
        weight.append(wt)
        quiet=all(4*((b>>(6*j))%64)<=j+1 for j in range(N))
        charge.append(0 if quiet else max(0,D*wt+L.w[i]-L.v[i]))
    total=sum(charge)+L.cost
    print('cost',L.cost,'allowance',sum(charge),'numerator',total,'target',B,'strict',strict,flush=True)
    assert sum(weight)==comb(N,R) and (total<=B*D if strict else total<(B+1)*D)
    def report(l,h):
        return f'⟨true,{coords[l][0]},{coords[h-1][0]},{sum(weight[l:h])},{sum(charge[l:h])}⟩'
    tops=[];mods=[]
    for i,(l,h)in enumerate(L.block):
        body=[]; pfs=[]
        for a,b in sub(l,h,cap):
            name='close'+str(a)
            body.append(f'lemma {name} : describe 29 {mask} {D} {L.names[a]} = {report(a,b)} := by rfl')
            pfs.append(name)
        nm='region'+str(i)
        body.append(f'lemma {nm} : describe 29 {mask} {D} {L.roots[i]} = {report(l,h)} := '+join(pfs,'attach'))
        tops.append(nm)
        mods.append(write(root,'SumPart'+str(i),[pr],body))
    test,rule=('afterRun','exactReport')if strict else('concluded','lastReport')
    body=[f'lemma last : {test} 29 7 {mask} {D} {B} {final_state} = true := by',
          '  apply '+rule+' '+join(tops,'attach'),'  decide +kernel',
          'theorem solve {F : Family 29} (G : Game F 7) '+' '.join(assum)]
    body.append('    '+('(non : (outs F).Nonempty) 'if strict else '')+f': F.card ≤ {B-int(strict)} := by')
    body+=['  have h0 := beginProof F master',*joins,*endpass]
    if strict:
        body.extend([f'  have E := G.out0 (z:={first}) non (by rfl) (by decide +kernel)',
                    f'  have f : face 29 (({current[len("(witnessDebit "):].rsplit(" ",1)[0]}).t.get {ix}).hi ∈ F := E',
                     '  have v := last',
                     '  rw [← receipt] at v',
                    f'  exact Nat.le_of_lt_succ (witnessStrict G h{step} f (by decide) v)'])
    else:
        body.extend(['  have v := last','  rw [← receipt] at v',
                     f'  exact below G h{step} (by decide) v'])
    body+=['','#print axioms solve']
    write(root,'Result',mods+checks,body)
    return total

def generate(root,src,label,limit=285,per=6,early=0):
    global prefix
    prefix=label
    assert prefix.isalpha()
    g.head=g.head.replace('namespace Four.Grid','namespace Four.Grid\nnamespace '+prefix)
    real=g.write
    def branch(root,mod,imports,body):
        return real(root,mod,imports,body+['end '+prefix])
    g.write=branch
    root.mkdir(exist_ok=True,parents=True)
    rows,index,D,B,ops,assum=load_rows(src)
    ledger=Sheets()
    get=walks(root,rows,index,ledger,limit,per,early)
    print('bound',B,'nrows',len(rows),'tables',len(get[1]),'touched',ledger.units,'peak',ledger.highest,flush=True)
    if not early:
        total=final(root,ledger,index,D,B,ops,assum,*get)
        m={'scale':D,'strict':B==902980,'numerator':total,'target':min(902979,B),
           'rows':len(rows),'groups':len(get[1]),'limit':limit,'per':per,
           'sha256':hashlib.sha256(src.read_bytes()).hexdigest()}
        (root/(prefix+'.json')).write_text(json.dumps(m,indent=2,sort_keys=True)+'\n')

if __name__=='__main__':generate(Path(sys.argv[2]),Path(sys.argv[1]),sys.argv[3],*map(int,sys.argv[4:]))
