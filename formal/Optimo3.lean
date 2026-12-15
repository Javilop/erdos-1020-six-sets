import Estabilidad
import Valor3

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


theorem within13 : Within 13 3 164 := by
  intro F G ho
  by_cases h : face 13 14391955452279266476032 ∈ F
  · exact Or.inl (G.with_last (m:=11) h (by rfl) (by decide +kernel))
  · exact Or.inr (Impc3.solve G (G.out0 ho (by rfl) (by decide +kernel)) h)


set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem at13 :
    Near 13 3 113 1 ∧ Realized 13 3 113 1 :=
  critical_case within13 (ℓ:=0) (by constructor <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem grown3 :
    ∀ n ≥ 16, star n 3 + 22 ≤ 22 * (n-6).choose 2 :=
  ratio_next (k:=1) (by decide) (by decide) (by decide +kernel) (
    ratio_next (k:=0) (by decide) (by decide) (by decide +kernel) (ratio_first (by decide) 6))

theorem sharp_distance3 (n : ℕ) (hn : 13 ≤ n) : Near n 3 113 1 := by
  by_cases t : 16 ≤ n
  · exact after_hm (r:=3) (by omega) (by decide) (result16 t) (grown3 _ t)
  interval_cases n
  · exact at13.1
  · exact after_seven (by decide) (by decide) result14.1 (by decide +kernel)
  · exact after_seven (by decide) (by decide) result15.1 (by decide +kernel)

#print axioms at13
#print axioms sharp_distance3

end Four
