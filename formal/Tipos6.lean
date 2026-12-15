import TeoremaHM
import Optimo6
import Modelos6

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem classification6 (n : ℕ) (hn : 24 ≤ n) : Classification n 6 := by
  by_cases late : 26 ≤ n
  · exact mixed_types (by decide) (by omega) (by omega) (result26up late) (shifted_hm6 _ late)
  interval_cases n
  · exact border_types (by decide) (by decide)
  · exact after_border_types (by decide) (ℓ:=147) (by constructor <;> decide +kernel)
      (by decide +kernel) within25 (by decide +kernel)


#print axioms classification6
end Four
