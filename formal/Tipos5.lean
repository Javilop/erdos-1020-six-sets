import TeoremaHM
import Optimo5
import Modelos5

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem classification5 (n : ℕ) (hn : 20 ≤ n) : Classification n 5 := by
  by_cases late : 23 ≤ n
  · exact mixed_types (by decide) (by omega) (by omega) (result23 late) (shifted_hm5 _ late)
  interval_cases n
  · exact border_types (by decide) (by decide)
  · exact after_border_types (by decide) (ℓ:=18) (by constructor <;> decide +kernel)
      (by decide +kernel) within21 (by decide +kernel)
  · exact seven_types (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) result22

#print axioms classification5
end Four
