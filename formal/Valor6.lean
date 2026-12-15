import Valor
import Puntos25
import Cierre26

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0

theorem nontrivial6 (n : ℕ) (hn : 24 ≤ n) :
    NontrivialValue n 6 (expected n 6) := by
  by_cases large : 26 ≤ n
  · have e : expected n 6 = hmBound n 6 := by
      unfold expected
      split
      · omega
      split
      · omega
      rfl
    rw [e]
    exact result26up large
  interval_cases n
  · exact border_nontrivial (by decide) (by decide)
  · have h := result25.1
    exact (show NontrivialValue 25 6 (expected 25 6) from by
      convert h using 1
      decide +kernel)

#print axioms nontrivial6
end Four
