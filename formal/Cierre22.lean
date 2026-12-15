import Tamiz
import Impa50
import Impa510
import Impa511

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000
theorem result22 :
    NontrivialValue 22 5 13776 ∧
     ∀ F : Family 22, Game F 5 → (outs F).Nonempty →
     F.card = 13776 → F = seven 22 5 := by
  refine seven_of_branches (k:=4) (z:=430732837535898784222550904977271816192) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by rfl) (by decide +kernel) ?_
  intro F G many noW
  have E := G.out1 (z:=432104592915477413921745528777724919808) (by decide) many (by rfl) (by decide +kernel)
  refine lt_of_le_of_lt (b := 13775) ?_ (by decide)
  by_cases h : face 22 432104592914200174198673311034889207808 ∈ F
  · by_cases s : face 22 432104592914200174198673311033781649408 ∈ F
    · exact Impa511.solve G s noW
    · exact Impa510.solve G h noW s
  · exact Impa50.solve G E noW h

#print axioms result22
end Four
