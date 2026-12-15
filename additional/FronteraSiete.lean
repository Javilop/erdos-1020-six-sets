import Avance33
import EnunciadoSiete

open Finset Erdos1020Proof
namespace Four.Next
set_option Elab.async false
set_option maxHeartbeats 1500000

def pivot29 := 2660582513570776187729954631707601103525993898835968

theorem combine_certificates
    (yes : ∀ {F : Family 29}, Game F 7 → face 29 pivot29 ∈ F → F.card ≤ 900928)
    (no : ∀ {F : Family 29}, Game F 7 → face 29 pivot29 ∉ F →
      (outs F).Nonempty → F.card ≤ 902979) : Base29 1 := by
  intro F G two
  by_cases h : face 29 pivot29 ∈ F
  · have := yes G h
    omega
  · have := no G h (card_pos.mp (by omega))
    omega

theorem restricted_value33 {n : ℕ} (v : Base29 1) (hn : 33 ≤ n) :
    NontrivialValue n 7 (n.choose 7 - (n-3).choose 7 + 1 - (n-10).choose 6) := by
  have t := (restricted33 (to_ordinary v) hn).1
  rw [expected,if_neg (by omega),if_neg (by omega)] at t
  exact t

#print axioms combine_certificates
#print axioms restricted_value33
end Four.Next
