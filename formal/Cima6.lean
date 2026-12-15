import Caracterizacion
import Tabla6

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem late_distance6 (n : ℕ) (hn : 26 ≤ n) : Near n 6 44 1 := by
  exact after_hm (r:=6) (by omega) (by decide) (result26up hn) (grown6 _ hn)

theorem top6 : Band 6 ∧ UniqueSharp 6 := by
  refine exact_edge (by decide) (by decide) ?_ late_distance6
  have c : boundaryCap 6 = 100799 := by decide +kernel
  rw [c]
  exact within25

#print axioms late_distance6
#print axioms top6
end Four
