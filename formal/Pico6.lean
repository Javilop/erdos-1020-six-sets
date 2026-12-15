import Estabilidad
import Puntos25

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem at25 :
    Near 25 6 3953 77 ∧ Realized 25 6 3953 77 :=
  critical_case within25 (ℓ:=147) (by constructor <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem grown6 :
    ∀ n ≥ 26, star n 6 + 22 ≤ 22 * (n-9).choose 5 :=
  ratio_next (k:=4) (by decide) (by decide) (by decide +kernel) (
    ratio_next (k:=3) (by decide) (by decide) (by decide +kernel) (
    ratio_next (k:=2) (by decide) (by decide) (by decide +kernel) (
    ratio_next (k:=1) (by decide) (by decide) (by decide +kernel) (
    ratio_next (k:=0) (by decide) (by decide) (by decide +kernel) (ratio_first (by decide) 9)))))

#print axioms at25
end Four
