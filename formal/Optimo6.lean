import Pico6
import Valor6

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem sharp_distance6 (n : ℕ) (hn : 25 ≤ n) : Near n 6 3953 77 := by
  by_cases t : 26 ≤ n
  · exact after_hm (r:=6) (by omega) (by decide) (result26up t) (grown6 _ t)
  interval_cases n
  · exact at25.1


#print axioms sharp_distance6

end Four
