"""Output Lean proofs of the weighted bounds using the already elaborated terminal states."""
from pathlib import Path
import math
import re
def run(r):
 n=4*r+1
 target=math.comb(n,r)-math.comb(n-3,r)
 base='BasesMargen' if r==5 else 'Margen5'
 out=[f'import {base}\nimport Caso{r}\nnamespace Four\nset_option maxHeartbeats 0\nset_option maxRecDepth 90000\nset_option Elab.async false\nset_option exponentiation.threshold 16384\n']
 blobs=[p.read_text()for p in Path('.').glob('Caso'+str(r)+'*.lean')]
 main=Path(f'Caso{r}.lean').read_text()
 step,expr,y=re.findall(r'def s\d+_(\d+) : State := ⟨(.*),(\d+)⟩',main)[-1]
 poses={key:int(raw,16) for doc in blobs for key,raw in re.findall(r'def (pos\d+_\d+) : ℕ := (0x[\da-f]+)',doc)}
 shs={key:raw for doc in blobs for key,raw in re.findall(r'def (sh\d+_\d+_\d+) : Sheet := (.*)',doc) if key in expr.split()}
 need=0
 def segment(m):
  nonlocal need
  key=m[0]
  if key not in shs:
   found=[v for doc in blobs if (v:=re.search('def '+key+' : Sheet := (.*)',doc))]
   assert len(found)==1
   shs[key]=found[0][1]
  adj=0
  for size,pos,val in re.findall(r'address (\d+) (pos\d+_\d+) (0x[\da-f]+)',shs[key]):
   p=poses[pos]
   z=int(val,16)
   for i in range(int(size)):
    a=p%2**192;b=(p>>192)%2**192;p>>=384
    l=z%2**48;h=(z>>48)%2**48;z>>=96
    zero=all(4*((b>>6*j)%64)<=j+1 for j in range(n))
    if zero:continue
    D=99500000 if (a>>12)%64 else 100500000
    w=1<<(b-a).bit_count()
    adj+=max(0,D*w+h-l)
   assert p==0 and z==0
  need+=adj
  name=key.replace('sh','mc')
  out.append(f'lemma {name} : Sheet.adjusted {n} {key} = {adj} := by rfl')
  return name
 proof=re.sub(r'sh\d+_\d+_\d+',segment,expr).replace('.fork','combineMargin')
 print(step,len(out)-1,int(y),need,99500000*target)
 assert int(y)+need<=99500000*target
 start=main.index('  intro F G\n  have h0 := beginProof F st'+str(r))
 ct=main[start:main.index('  exact finalBound',start)]
 out.append(f'lemma stable_base{r} : Stable {n} {r} := by\n{ct}  apply exactMargin (by decide) G h{step}\n  apply closeMargin last{r} {proof}\n  decide +kernel\n')
 out.append(f'lemma stable{r} : ∀ n ≥ {n}, Stable n {r} :=\n  spread (by decide) (by decide) (by decide) stable_base{r} (fun n hn => stable{r-1} n (by omega))\n\n#print axioms stable{r}\nend Four\n')
 Path(f'Margen{r}.lean').write_text('\n'.join(out))
if __name__=='__main__':run(5);run(6)
