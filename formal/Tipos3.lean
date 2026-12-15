import TeoremaHM
import Optimo3

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem classification3 (n : ℕ) (hn : 12 ≤ n) : Classification n 3 := by
  by_cases late : 16 ≤ n
  · exact mixed_types (by decide) (by omega) (by omega) (result16 late) (shifted_hm3 _ late)
  interval_cases n
  · exact border_types (by decide) (by decide)
  · exact after_border_types (by decide) (ℓ:=0) (by constructor <;> decide +kernel)
      (by decide +kernel) within13 (by decide +kernel)
  · exact seven_types (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) result14
  · exact seven_types (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) result15

#print axioms classification3
end Four
