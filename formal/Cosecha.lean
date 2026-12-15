import Forzadas

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

/-- Relabel the witnesses, and count the forced ones only in the
    columns carrying a positive cost. -/
lemma collect {L t : ℕ} {y : Relabel n → ℝ} {β : ℝ} (hr : 0 < L)
    (test : ∀ Z ∈ U.powersetCard r, permCost r (paidBy Z y) ≤ β)
    (bp : 0 ≤ β) (yp : ∀ σ, 0 ≤ y σ)
    (w : ∀ σ : Relabel n, 0 < y σ → L ≤ (quietLayer (U.map σ.toEmbedding) r).card)
    (cap : U.card.choose r ≤ t*L) :
    permCost r y ≤ (t:ℝ)*β := by
  let H := U.powersetCard r
  have lower (σ : Relabel n) : (L:ℝ)*y σ ≤ ∑ Z ∈ H, paidBy Z y σ := by
    have e : (H.filter (fun Z => quiet (Z.map σ.toEmbedding))).card =
        (quietLayer (U.map σ.toEmbedding) r).card := by
      simp only [quietLayer,powersetCard_map,filter_map,card_map,H,Function.comp_def]
      rfl
    simp only [paidBy,← sum_filter,sum_const,nsmul_eq_mul,e]
    rcases (yp σ).eq_or_lt with hz|pos
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast w σ pos) pos.le
  have h := mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun σ _ => lower σ))
    (Nat.cast_nonneg (α:=ℝ) (n.choose r))
  rw [← mul_sum,sum_comm] at h
  conv at h => rhs; rw [mul_sum]
  have high : (∑ Z ∈ H, permCost r (paidBy Z y)) ≤ (t:ℝ)*L*β := by
    apply (sum_le_sum test).trans
    rw [sum_const,nsmul_eq_mul,card_powersetCard]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap) bp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < L by exact_mod_cast hr)
  unfold permCost
  rw [mul_left_comm,← mul_assoc (L:ℝ) (t:ℝ),mul_comm (L:ℝ) (t:ℝ)]
  exact h.trans high

lemma full_quiet (hr : 0 < r) (hn : 4*r = n) (hp : i.val+1 = n) (a : A.card = r)
    (q : quiet A) : i ∈ A := by
  by_contra hb
  have l (j : Fin n) (hj : j ∈ A) : j.val < n-1 := by
    have ne : j.val ≠ i.val := fun h => hb ((Fin.ext h : j = i) ▸ hj)
    omega
  have t := q (n-1) (by omega)
  rw [occ,cut,filter_true_of_mem l,a] at t
  omega

theorem many_quiet (hr : 0 < r) (hn : 4*r = n) (hp : i.val+1 = n)
    (h : i ∈ U) (s : U.card = n-2) :
    ballot (n-3) (r-1) ≤ (quietLayer U r).card := by
  let W := U.erase i
  have w : W.card = n-3 := by rw [show W = _ from rfl,card_erase_of_mem h,s]; omega
  have low := quiet_count W (r-1)
  rw [w] at low
  apply low.trans
  have out {B} (f : B ∈ quietLayer W (r-1)) : i ∉ B :=
    fun m => notMem_erase i U ((in_quiet.mp f).1 m)
  refine card_le_card_of_injOn (fun B => insert i B) ?_ ?_
  · intro B b
    obtain ⟨inc,t,q⟩ := in_quiet.mp b
    exact in_quiet.mpr ⟨insert_subset h (inc.trans (erase_subset _ _)),
      (card_insert_of_notMem (out b)).trans (by omega), q.adjoin (by omega)⟩
  · intro B b C c e
    simpa only [erase_insert (out b),erase_insert (out c)] using
      congrArg (fun T : Edge n => T.erase i) e

#print axioms Four.LP.collect
#print axioms Four.LP.many_quiet

end LP
end Four
