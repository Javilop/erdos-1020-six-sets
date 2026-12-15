import Tamiz
import Impb40
import Impb41

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000
theorem result19 :
    NontrivialValue 19 4 1841 ∧
     ∀ F : Family 19, Game F 4 → (outs F).Nonempty →
     F.card = 1841 → F = seven 19 4 := by
  refine seven_of_branches (k:=3) (z:=1313446993341236546223789343506432) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by rfl) (by decide +kernel) ?_
  intro F G many noW
  have E := G.out1 (z:=1318678567246940350102913367146496) (by decide) many (by rfl) (by decide +kernel)
  refine lt_of_le_of_lt (b := 1840) ?_ (by decide)
  by_cases h : face 19 1318677309657059171303903962857472 ∈ F
  · exact Impb41.solve G h noW
  · exact Impb40.solve G E noW h

#print axioms result19
end Four
