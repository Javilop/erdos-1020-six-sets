import Tamiz
import Frontera

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



/-- The nontrivial problem allows every r-set as a candidate, but no
    three-element set may meet every member. -/
def expected (n r : ℕ) :=
  if n ≤ 4*r+1 then (4*r-1).choose r else
  if (r=3 ∧ n≤15) ∨ (r=4 ∧ n≤19) ∨ (r=5 ∧ n≤22) then sevenSize n r else hmBound n r

lemma border_nontrivial (hr : 2 ≤ r) (hn : 4*r = n) :
    NontrivialValue n r (expected n r) := by
  rw [expected,if_pos (by omega : n ≤ 4*r+1)]
  have ok := clique_ok (n:=n) hr (by omega)
  refine ⟨?_,clique n r,ok.1,ok.2,clique_size (by omega)⟩
  intro F L _
  rw [hn]
  exact (kleitman (by omega) hn).1 F L.unif L.free

#print axioms border_nontrivial
end Four
