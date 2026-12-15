import Caracterizacion
import Tabla5

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem late_distance5 (n : ℕ) (hn : 22 ≤ n) : Near n 5 44 1 := by
  by_cases t : 23 ≤ n
  · exact after_hm (r:=5) (by omega) (by decide) (result23 t) (grown5 _ t)
  interval_cases n
  · exact after_seven (by decide) (by decide) result22.1 (by decide +kernel)

theorem top5 : Band 5 ∧ UniqueSharp 5 := by
  refine exact_edge (by decide) (by decide) ?_ late_distance5
  have c : boundaryCap 5 = 11609 := by decide +kernel
  rw [c]
  exact within21

#print axioms late_distance5
#print axioms top5
end Four
