import Reetiquetar
import Frecuencia

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

lemma paid_total (r : ℕ) (g : Relabel n → ℝ) :
    (∑ Z ∈ layer n r, permCost r (paidBy Z g)) = (ballot n r:ℝ)*permCost r g := by
  have e (σ : Relabel n) : (∑ Z ∈ layer n r, paidBy Z g σ) = (ballot n r:ℝ)*g σ := by
    have eq : ((layer n r).filter (fun Z => quiet (Z.map σ.toEmbedding))).card =
        (quietLayer ((univ : Edge n).map σ.toEmbedding) r).card := by
      simp only [quietLayer,layer,powersetCard_map,filter_map,card_map,Function.comp_def]
      rfl
    have full : (univ : Edge n).map σ.toEmbedding = univ :=
      eq_univ_of_card _ (by rw [card_map,card_univ])
    rw [full,quiet_exact] at eq
    simp only [paidBy,← sum_filter,sum_const,nsmul_eq_mul,eq]
  unfold permCost
  rw [← mul_sum,sum_comm]
  simp only [e]
  rw [← mul_sum,mul_left_comm]

theorem anchored_slope (hr : 0 < r) (hn : 4*r = n) (G : PartitionTests x r)
    {z : Fin n} (hp : z.val+1 = n) (a : A.card+1 = r) (ne : i ≠ j)
    (ia : i ∉ A) (ja : j ∉ A) (s : Z.card = r) (u : i ∈ Z) (v : j ∉ Z) :
    permCost r (paidBy Z (admissibleSlope x z i j A)) ≤ 68*partBudget x r := by
  let T := pointing r i j
  let g := admissibleSlope x z i j A
  let b := partBudget x r
  let c := permCost r (paidBy Z g)
  have nonneg := budget_pos hr hn G
  have pos : 0 < (T.card:ℝ) := by
    exact_mod_cast card_pos.mpr (show T.Nonempty from ⟨Z,point_mem.mpr ⟨s,u,v⟩⟩)
  have h (W : Edge n) (w : W ∈ T) : c ≤ 4*b + permCost r (paidBy W g) := by
    obtain ⟨q,y,d⟩ := point_mem.mp w
    exact pay_change hr hn G a ne ia ja (s.trans q.symm) u v y d
  have low := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at low
  have tt : T ⊆ layer n r := filter_subset _ _
  have bound : (∑ W ∈ T, permCost r (paidBy W g)) ≤ (ballot n r:ℝ)*permCost r g := by
    rw [← paid_total]
    apply sum_le_sum_of_subset_of_nonneg tt
    intro W _ _
    unfold permCost
    refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun σ _ => ?_)
    unfold paidBy
    split
    · exact slope_pos _ _ _ _ _ _
    · exact le_rfl
  have top : (ballot n r : ℝ)*(36*(r:ℝ)) ≤ 64*(T.card:ℝ) := by
    exact_mod_cast (slope_ratio hr hn).trans (Nat.mul_le_mul_left 64 (pointing_size hr ne))
  have big := mul_le_mul_of_nonneg_left (slope_cost hr hn G hp a ne ia ja)
    (Nat.cast_nonneg (α:=ℝ) (ballot n r))
  have e := mul_le_mul_of_nonneg_right top nonneg
  apply le_of_mul_le_mul_left _ pos
  change (T.card:ℝ)*c ≤ (T.card:ℝ)*(68*b)
  change _ ≤ (ballot n r:ℝ)*permCost r g at bound
  change (ballot n r:ℝ)*permCost r g ≤ (ballot n r:ℝ)*(36*(r:ℝ)*b) at big
  change _ * b ≤ _ * b at e
  linarith only [low,bound,big,e]

#print axioms Four.LP.paid_total
#print axioms Four.LP.anchored_slope

end LP

end Four
