import Piso26

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem propagate6
    (H : ∀ F : Family 26, Game F 6 →
      face 26 8699414507922041179783838289977589103247753216 ∈ F → F.card ≤ 123095) :
    ∀ n ≥ 26, Omit n 6 9 1 := by
  refine omit_up (k:=4) (by decide) (by decide) (by decide) ?_ aux5
  refine omit_base (k:=5) (by decide) ?_
  intro F G two
  have v := H F G (G.out1 (by decide) two (by rfl) (by decide +kernel))
  exact le_trans (Nat.add_le_add_right v _) (by decide +kernel)

end Four
