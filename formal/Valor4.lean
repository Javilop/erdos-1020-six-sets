import Valor
import Puntos17
import Cierre18
import Cierre19
import Cierre20

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0

theorem nontrivial4 (n : ℕ) (hn : 16 ≤ n) :
    NontrivialValue n 4 (expected n 4) := by
  by_cases large : 20 ≤ n
  · have e : expected n 4 = hmBound n 4 := by
      unfold expected
      split
      · omega
      split
      · omega
      rfl
    rw [e]
    exact result20 large
  interval_cases n
  · exact border_nontrivial (by decide) (by decide)
  · have h := result17.1
    exact (show NontrivialValue 17 4 (expected 17 4) from by
      convert h using 1
      decide +kernel)
  · have h := result18.1
    exact (show NontrivialValue 18 4 (expected 18 4) from by
      convert h using 1
      decide +kernel)
  · have h := result19.1
    exact (show NontrivialValue 19 4 (expected 19 4) from by
      convert h using 1
      decide +kernel)

#print axioms nontrivial4
end Four
