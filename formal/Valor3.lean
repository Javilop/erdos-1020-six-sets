import Valor
import Cierre13
import Cierre14
import Cierre15
import Cierre16

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0

theorem nontrivial3 (n : ℕ) (hn : 12 ≤ n) :
    NontrivialValue n 3 (expected n 3) := by
  by_cases large : 16 ≤ n
  · have e : expected n 3 = hmBound n 3 := by
      unfold expected
      split
      · omega
      split
      · omega
      rfl
    rw [e]
    exact result16 large
  interval_cases n
  · exact border_nontrivial (by decide) (by decide)
  · have h := result13.1
    exact (show NontrivialValue 13 3 (expected 13 3) from by
      convert h using 1
      decide +kernel)
  · have h := result14.1
    exact (show NontrivialValue 14 3 (expected 14 3) from by
      convert h using 1
      decide +kernel)
  · have h := result15.1
    exact (show NontrivialValue 15 3 (expected 15 3) from by
      convert h using 1
      decide +kernel)

#print axioms nontrivial3
end Four
