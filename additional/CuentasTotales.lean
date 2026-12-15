import PrimerUmbral
import Corolarios

open Finset Erdos1020Proof
namespace Four.Next
variable {n r k j m : ℕ}
set_option maxHeartbeats 1200000
set_option Elab.async false

/-- A single formula, including both sides of the transition. The binomial
    in the second term is zero above the clique threshold. -/
theorem extended_count (hr : 3 ≤ r) (hu : r ≤ 6) (hm : boundaryCap r < m) :
    (allAt (4*r+1) r m).card =
      (4*r+1).choose 3 * (star (4*r+1) r).choose m +
      (4*r+1).choose (4*r-1) * ((4*r-1).choose r).choose m := by
  have t := threshold_extra hr hu
  unfold boundaryCap at hm
  rw [split_count (r:=r) (by omega) (by omega) (by omega)]
  by_cases h : m ≤ (4*r-1).choose r
  · have eq := top_layer_size hr hu (k := (4*r-1).choose r - m) (by omega)
    rw [Nat.sub_sub_self h,Nat.choose_symm h] at eq
    rw [eq]
  · have v := (restricted_matching hr hu (n:=4*r+1) (by omega)).1
    rw [expected,if_pos (le_refl _)] at v
    have z : restrictedLayer (4*r+1) r m = ∅ := by
      apply eq_empty_of_forall_notMem
      intro F hF
      obtain ⟨L,Q,sz⟩ := restricted_mem.mp hF
      have := v.1 F L Q
      omega
    rw [z,card_empty,Nat.choose_eq_zero_of_lt (by omega : (4*r-1).choose r < m),mul_zero]

theorem total25 (m : ℕ) (hm : 100800 ≤ m) :
    (allAt 25 6 m).card =
      2300 * (102487 : ℕ).choose m + 300 * (100947 : ℕ).choose m := by
  have h := extended_count (r := 6) (m := m) (by decide) (by decide)
    (by rw [show boundaryCap 6 = 100799 by decide +kernel]; omega)
  rw [show Nat.choose (4*6+1) 3 = 2300 by decide +kernel,
      show star (4*6+1) 6 = 102487 by decide +kernel,
      show Nat.choose (4*6+1) (4*6-1) = 300 by decide +kernel,
      show Nat.choose (4*6-1) 6 = 100947 by decide +kernel] at h
  exact h


#print axioms extended_count
#print axioms total25
end Four.Next
