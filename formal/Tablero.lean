import Socios
import Tasa

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

lemma saved (hr : 0 < r) (hn : 4*r = n) (G : PartitionTests x r) (s : Z.card = r) :
    (partners r : ℝ)*x Z + ∑ A ∈ (univ \ Z).powersetCard r, freeRow x Z A ≤
    ∑ A ∈ (univ \ Z).powersetCard r, insideLoss x A := by
  by_cases q : quiet Z
  · rw [G.zero _ s q,mul_zero,zero_add]
    exact sum_le_sum fun A a => row_le G (mem_powersetCard.mp a).2 _
  · simp only [freeRow,if_neg q,sum_const_zero,add_zero]
    have h : (univ \ Z).card = 3*r := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,s];omega
    exact average_universe hr h _ (split_le G s)

lemma limited (hr : 3 ≤ r) (hn : 4*r = n) (G : PartitionTests x r) (s : Z.card = r) :
    ((partners r:ℝ) - (badMax r:ℝ))*x Z ≤
      ∑ A ∈ (univ \ Z).powersetCard r, regularLoss x A := by
  let f (A : Edge n) := regularLoss x A + (if band4 n ⊆ A then x Z else 0)
  have nx := (G.range _ s).1
  have h : (univ \ Z).card = 3*r := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,s];omega
  have avg : (partners r : ℝ)*x Z ≤ ∑ A ∈ (univ \ Z).powersetCard r, f A := by
    apply average_universe (by omega) h
    intro a out u d
    by_cases some : ∃ j, band4 n ⊆ a j
    · obtain ⟨j,hj⟩ := some
      have hh : x Z ≤ f (a j) := by simp [f,regularLoss,hj]
      apply hh.trans
      apply single_le_sum (f:=fun i => f (a i)) _ (mem_univ j)
      intro t _
      exact add_nonneg (regular_pos G (u t)) (by split <;> first | exact nx | exact le_rfl)
    · push Not at some
      have e (i : Fin 3) : f (a i) = insideLoss x (a i) := by simp [f,regularLoss,some i]
      simp_rw [e]
      exact split_le G s a out u d
  unfold f at avg
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at avg
  have le : ((((univ \ Z).powersetCard r).filter (fun A => band4 n ⊆ A)).card : ℝ)
      ≤ (badMax r:ℝ) := by exact_mod_cast bad_count (by omega) h
  linarith only [avg,mul_le_mul_of_nonneg_right le nx]

#print axioms Four.LP.saved
#print axioms Four.LP.limited

end LP

end Four
