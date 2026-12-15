import Caracterizacion
import Tabla4

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem late_distance4 (n : ℕ) (hn : 18 ≤ n) : Near n 4 44 1 := by
  by_cases t : 20 ≤ n
  · exact after_hm (r:=4) (by omega) (by decide) (result20 t) (grown4 _ t)
  interval_cases n
  · exact after_seven (by decide) (by decide) result18.1 (by decide +kernel)
  · exact after_seven (by decide) (by decide) result19.1 (by decide +kernel)

theorem top4 : Band 4 ∧ UniqueSharp 4 := by
  refine exact_edge (by decide) (by decide) ?_ late_distance4
  have c : boundaryCap 4 = 1362 := by decide +kernel
  rw [c]
  exact within17

#print axioms late_distance4
#print axioms top4
end Four
