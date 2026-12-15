import Estabilidad
import Valor4

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem at17 :
    Near 17 4 502 7 ∧ Realized 17 4 502 7 :=
  critical_case within17 (ℓ:=2) (by constructor <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem grown4 :
    ∀ n ≥ 20, star n 4 + 22 ≤ 22 * (n-7).choose 3 :=
  ratio_next (k:=2) (by decide) (by decide) (by decide +kernel) (
    ratio_next (k:=1) (by decide) (by decide) (by decide +kernel) (
    ratio_next (k:=0) (by decide) (by decide) (by decide +kernel) (ratio_first (by decide) 7)))

theorem sharp_distance4 (n : ℕ) (hn : 17 ≤ n) : Near n 4 502 7 := by
  by_cases t : 20 ≤ n
  · exact after_hm (r:=4) (by omega) (by decide) (result20 t) (grown4 _ t)
  interval_cases n
  · exact at17.1
  · exact after_seven (by decide) (by decide) result18.1 (by decide +kernel)
  · exact after_seven (by decide) (by decide) result19.1 (by decide +kernel)

#print axioms at17
#print axioms sharp_distance4

end Four
