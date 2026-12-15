import TeoremaHM
import Optimo4
import Modelos4

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem classification4 (n : ℕ) (hn : 16 ≤ n) : Classification n 4 := by
  by_cases late : 20 ≤ n
  · exact mixed_types (by decide) (by omega) (by omega) (result20 late) (shifted_hm4 _ late)
  interval_cases n
  · exact border_types (by decide) (by decide)
  · exact after_border_types (by decide) (ℓ:=2) (by constructor <;> decide +kernel)
      (by decide +kernel) within17 (by decide +kernel)
  · exact seven_types (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) result18
  · exact seven_types (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) result19

#print axioms classification4
end Four
