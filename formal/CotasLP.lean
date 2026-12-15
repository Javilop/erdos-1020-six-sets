import Envolvente

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}
lemma real_identity (G : Local x r) (hn : 3 ≤ n) :
    (∑ A ∈ layer n r, |x A - central A|) + size x r =
      (star n r:ℝ) + 2 * size (exterior x) r := by
  rw [← central_size hn r]
  unfold size
  rw [← sum_add_distrib,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro A h
  obtain ⟨l,u⟩ := G.range A (mem_powersetCard.mp h).2
  simp only [central,exterior]
  split
  · rw [sub_zero,abs_of_nonneg l];ring
  · rw [abs_of_nonpos (sub_nonpos.mpr u)];ring

/-- Full result for arbitrary real marginals and the local constraints.
    Equality forces the indicator of the three-centre star on the layer. -/
theorem fractional (hr : 3 ≤ r) (hr' : r ≤ 6) (hn : 4*r+1 ≤ n)
    (x : Edge n → ℝ) (G : Local x r) :
    (∑ A ∈ layer n r, |x A - central A|) ≤ 200 * ((star n r:ℝ) - size x r) ∧
    size x r ≤ (star n r:ℝ) ∧
    (size x r = (star n r:ℝ) ↔ ∀ A : Edge n, A.card = r → x A = central A) := by
  have d := real_identity G (by omega)
  have st := local_stability hr hr' hn x G
  have z : 0 ≤ ∑ A ∈ layer n r, |x A - central A| :=
    sum_nonneg fun _ _ => abs_nonneg _
  have cost : (∑ A ∈ layer n r, |x A - central A|) ≤ 200 * ((star n r:ℝ) - size x r) := by
    linarith
  refine ⟨cost,by linarith,?_⟩
  constructor
  · intro mx A a
    have le := single_le_sum (f:=fun B => |x B - central B|) (fun _ _ => abs_nonneg _)
      (show A ∈ layer n r from mem_powersetCard.mpr ⟨subset_univ _,a⟩)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _)))
  · intro eq
    rw [← central_size (by omega) r]
    exact sum_congr rfl fun A ha => eq A (mem_powersetCard.mp ha).2


/-- The maximum is attained under the local conditions. -/
theorem sharp_fractional (hr : 3 ≤ r) (hr' : r ≤ 6) (hn : 4*r+1 ≤ n) :
    (∀ x : Edge n → ℝ, Local x r → size x r ≤ (star n r:ℝ)) ∧
    ∃ x : Edge n → ℝ, Local x r ∧ size x r = (star n r:ℝ) := by
  have t := central_feasible (n:=n) (by omega) r
  exact ⟨fun _ h => (fractional hr hr' hn _ h).2.1,
    central,⟨t.range,t.avoid⟩,central_size (by omega) r⟩

#print axioms Four.LP.fractional
#print axioms Four.LP.sharp_fractional
end LP
end Four
