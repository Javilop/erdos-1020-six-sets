import Valor
import Puntos21
import Cierre22
import Cierre23

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0

theorem nontrivial5 (n : ℕ) (hn : 20 ≤ n) :
    NontrivialValue n 5 (expected n 5) := by
  by_cases large : 23 ≤ n
  · have e : expected n 5 = hmBound n 5 := by
      unfold expected
      split
      · omega
      split
      · omega
      rfl
    rw [e]
    exact result23 large
  interval_cases n
  · exact border_nontrivial (by decide) (by decide)
  · have h := result21.1
    exact (show NontrivialValue 21 5 (expected 21 5) from by
      convert h using 1
      decide +kernel)
  · have h := result22.1
    exact (show NontrivialValue 22 5 (expected 22 5) from by
      convert h using 1
      decide +kernel)

#print axioms nontrivial5
end Four
