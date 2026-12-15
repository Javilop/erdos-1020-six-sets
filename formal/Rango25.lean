import Recuento
import Pico6

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

/-- The interval at 25 points uses none of the rank-six calculations on 26 points. -/
theorem band25 : Band 6 := by
  obtain ⟨t,floor,thin,thin',_⟩ := boundary_data (r:=6) (by decide) (by decide)
  have a : Within (4*6+1) 6 (boundaryCap 6) := by
    rw [show boundaryCap 6 = 100799 by decide +kernel]
    exact within25
  intro F
  exact band_iff a t (by decide) rfl floor thin thin'

theorem support25 (F : Family 25) :
    (Legal F 6 ∧ LargeCover F ∧ 100800 ≤ F.card) ↔
      ∃! U : Edge 25, U.card = 23 ∧ F ⊆ U.powersetCard 6 ∧
        (U.powersetCard 6 \ F).card ≤ 147 := by
  have t := band25 F
  rw [show boundaryCap 6 = 100799 by decide +kernel] at t
  exact t

theorem layers25 (k : ℕ) (hk : k ≤ 147) :
    (restrictedLayer 25 6 (100947-k)).card = 300 * (100947 : ℕ).choose k := by
  have t := labelled_count (r:=6) (by decide) (by decide) band25 (j:=k) hk
  rw [show Nat.choose (4*6-1) 6 = 100947 by decide +kernel,
      show Nat.choose (4*6+1) (4*6-1) = 300 by decide +kernel] at t
  exact t

theorem count25 : (restrictedLayer 25 6 100947).card = 300 := by
  simpa using layers25 0 (by decide)

theorem second25 : (restrictedLayer 25 6 100946).card = 30284100 := by
  have t := layers25 1 (by decide)
  rw [Nat.choose_one_right] at t
  exact t
#print axioms band25
#print axioms support25
#print axioms layers25
#print axioms count25
#print axioms second25

end Four
