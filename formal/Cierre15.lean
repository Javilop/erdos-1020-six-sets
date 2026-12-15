import Tamiz
import Impb30
import Impb31

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000
theorem result15 :
    NontrivialValue 15 3 203 ∧
     ∀ F : Family 15, Game F 3 → (outs F).Nonempty →
     F.card = 203 → F = seven 15 3 := by
  refine seven_of_branches (k:=2) (z:=58642496900671534731886592) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by rfl) (by decide +kernel) ?_
  intro F G many noW
  have E := G.out1 (z:=58949525680256202475569152) (by decide) many (by rfl) (by decide +kernel)
  refine lt_of_le_of_lt (b := 202) ?_ (by decide)
  by_cases h : face 15 58944728355575193133121536 ∈ F
  · exact Impb31.solve G h noW
  · exact Impb30.solve G E noW h

#print axioms result15
end Four
