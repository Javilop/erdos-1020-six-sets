import IgualdadHM
import Cierre26

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem shifted_hm6 : ∀ n ≥ 26, ShiftedMixed n 6 := by
  refine mixed_up (k:=4) (by decide) (by decide) ?_ aux5
  apply mixed_base (k:=5) (b:=123095) (by decide) (by decide) (by decide +kernel)
  intro F G many
  have ext := G.out1 (z:=8699414507922041179783838289977589103247753216) (by decide) many (by rfl) (by decide +kernel)
  by_cases x : face 26 8699414507922041098040496012166417316212375552 ∈ F
  · exact Impia.solve G x
  by_cases y : face 26 8699060527839524820666396725364031558615564288 ∈ F
  · exact Impib.solve G y x
  · exact Impob.solve G ext x y

#print axioms shifted_hm6
end Four
