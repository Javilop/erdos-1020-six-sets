import Caracterizacion
import Tabla3

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem late_distance3 (n : ℕ) (hn : 14 ≤ n) : Near n 3 44 1 := by
  by_cases t : 16 ≤ n
  · exact after_hm (r:=3) (by omega) (by decide) (result16 t) (grown3 _ t)
  interval_cases n
  · exact after_seven (by decide) (by decide) result14.1 (by decide +kernel)
  · exact after_seven (by decide) (by decide) result15.1 (by decide +kernel)

theorem top3 : Band 3 ∧ UniqueSharp 3 := by
  refine exact_edge (by decide) (by decide) ?_ late_distance3
  have c : boundaryCap 3 = 164 := by decide +kernel
  rw [c]
  exact within13

#print axioms late_distance3
#print axioms top3
end Four
