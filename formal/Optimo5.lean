import Pico5
import Valor5

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem sharp_distance5 (n : ℕ) (hn : 21 ≤ n) : Near n 5 2963 51 := by
  by_cases t : 23 ≤ n
  · exact after_hm (r:=5) (by omega) (by decide) (result23 t) (grown5 _ t)
  interval_cases n
  · exact at21.1
  · exact after_seven (by decide) (by decide) result22.1 (by decide +kernel)

#print axioms sharp_distance5

end Four
