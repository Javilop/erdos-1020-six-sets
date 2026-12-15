import Estabilidad
import Puntos21

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem at21 :
    Near 21 5 2963 51 ∧ Realized 21 5 2963 51 :=
  critical_case within21 (ℓ:=18) (by constructor <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem grown5 :
    ∀ n ≥ 23, star n 5 + 22 ≤ 22 * (n-8).choose 4 :=
  ratio_next (k:=3) (by decide) (by decide) (by decide +kernel) (
    ratio_next (k:=2) (by decide) (by decide) (by decide +kernel) (
    ratio_next (k:=1) (by decide) (by decide) (by decide +kernel) (
    ratio_next (k:=0) (by decide) (by decide) (by decide +kernel) (ratio_first (by decide) 8))))

#print axioms at21
end Four
