import Tamiz
import Impa30
import Impa31

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000
theorem result14 :
    NontrivialValue 14 3 182 ∧
     ∀ F : Family 14, Game F 3 → (outs F).Nonempty →
     F.card = 182 → F = seven 14 3 := by
  refine seven_of_branches (k:=2) (z:=916289014072991639666688) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by rfl) (by decide +kernel) ?_
  intro F G many noW
  have E := G.out1 (z:=921086338754002089672704) (by decide) many (by rfl) (by decide +kernel)
  refine lt_of_le_of_lt (b := 181) ?_ (by decide)
  by_cases h : face 14 916289014072992747225088 ∈ F
  · exact Impa31.solve G h noW
  · exact Impa30.solve G E noW h

#print axioms result14
end Four
