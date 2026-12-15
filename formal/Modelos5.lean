import IgualdadHM
import Cierre23

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem shifted_hm5 : ∀ n ≥ 23, ShiftedMixed n 5 := by
  refine mixed_up (k:=3) (by decide) (by decide) ?_ (fun _ hn =>
    omit_raise (k:=2) (first_4 _ (by omega)) (by omega))
  apply mixed_base (k:=4) (b:=16780) (by decide) (by decide) (by decide +kernel)
  intro F G many
  by_cases X : face 23 27654693946589277251268641905576346124288 ∈ F
  · exact Impd51.solve G X
  · exact Impd50.solve G (G.out1 (by decide) many (by rfl) (by decide +kernel)) X

#print axioms shifted_hm5
end Four
