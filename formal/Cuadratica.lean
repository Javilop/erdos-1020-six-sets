import PerdidaGlobal

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

/-- Only the box, the partition inequalities and the forced zeros are
    used. No upper bound on the uniformity, nor any order on the weights. -/
theorem polynomial_stability (hr : 0 < r) (hn : 4*r = n) (G : PartitionTests x r) :
    (∑ A ∈ layer n r, |x A - initial (n-1) A|) ≤
      (8*(3*(r:ℝ)+1)*(17*(r:ℝ)+1)-1)*(((n-1).choose r:ℝ)-size x r) := by
  let i : Fin n := ⟨n-1, by omega⟩
  have p : i.val+1 = n := by simp [i];omega
  obtain ⟨h,q⟩ := dist_start G p
  have t := holes_all hr hn G p
  rw [h]
  linarith only [q,t]

theorem partition_polynomial (hr : 0 < r) (hn : 4*r = n) (G : Local x r) :
    (∑ A ∈ layer n r, |x A - initial (n-1) A|) ≤
      (8*(3*(r:ℝ)+1)*(17*(r:ℝ)+1)-1)*(((n-1).choose r:ℝ)-size x r) :=
  polynomial_stability hr hn G.toTests

theorem partition_unique (hr : 0 < r) (hn : 4*r = n) (G : PartitionTests x r) :
    size x r ≤ ((n-1).choose r:ℝ) ∧ (size x r = ((n-1).choose r:ℝ) ↔
      ∀ A : Edge n, A.card = r → x A = initial (n-1) A) := by
  have w := budget_pos hr hn G
  unfold partBudget at w
  have t := nonneg_of_mul_nonneg_right w (mul_pos
    (show (0:ℝ) < Fintype.card (Relabel n) by exact_mod_cast Fintype.card_pos) (by norm_num))
  refine ⟨sub_nonneg.mp t,?_,?_⟩
  · intro e A a
    have d := polynomial_stability hr hn G
    rw [e,sub_self,mul_zero] at d
    have m : A ∈ layer n r := mem_powersetCard.mpr ⟨subset_univ _,a⟩
    have z := single_le_sum (f:=fun a => |x a - initial (n-1) a|)
      (fun _ _ => abs_nonneg _) m
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (z.trans d) (abs_nonneg _)))
  · intro e
    rw [← initial_size (show n-1 ≤ n by omega) r]
    exact sum_congr rfl fun A a => e A (mem_powersetCard.mp a).2

#print axioms Four.LP.polynomial_stability
#print axioms Four.LP.partition_polynomial
#print axioms Four.LP.partition_unique

end LP

end Four
