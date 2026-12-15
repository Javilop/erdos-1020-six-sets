import IgualdadHM
import Cierre20

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem shifted_hm4 : ∀ n ≥ 20, ShiftedMixed n 4 := by
  refine mixed_up (k:=2) (by decide) (by decide) ?_ (fun _ hn =>
    omit_raise (k:=1) (first_3 _ (by omega)) (by omega))
  apply mixed_base (k:=3) (b:=2179) (by decide) (by decide) (by decide +kernel)
  intro F G many
  by_cases X : face 20 84395428303799310123711773240721408 ∈ F
  · exact Impd41.solve G X
  · exact Impd40.solve G (G.out1 (by decide) many (by rfl) (by decide +kernel)) X

#print axioms shifted_hm4
end Four
