import Cosecha

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

noncomputable def admissibleSlope (x : Edge n → ℝ) (z i j : Fin n) (A : Edge n)
    (σ : Relabel n) : ℝ :=
  if z ≠ σ i ∧ z ≠ σ j then |gradient x i j A σ| else 0

lemma slope_pos (x : Edge n → ℝ) (z i j : Fin n) (A : Edge n) (σ : Relabel n) :
    0 ≤ admissibleSlope x z i j A σ := by
  unfold admissibleSlope
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem slope_cost (hr : 0 < r) (hn : 4*r = n) (G : PartitionTests x r)
    {z : Fin n} (hp : z.val+1 = n) (a : A.card+1=r) (ne : i ≠ j)
    (ia : i ∉ A) (ja : j ∉ A) :
    permCost r (admissibleSlope x z i j A) ≤
      36*r*partBudget x r := by
  let U := (univ : Edge n) \ ({i,j} : Edge n)
  have size : U.card = n-2 := by simp [U,card_sdiff_of_subset,ne]
  have low := ballot_pair hr hn
  have pos : 0 < ballot (n-3) (r-1) := by
    by_contra! h
    have := Nat.choose_pos (show r ≤ n-2 by omega)
    rw [show ballot (n-3) (r-1) = 0 by omega,mul_zero] at low
    omega
  have bound : 36*(r:ℝ)*partBudget x r = ((6*r : ℕ):ℝ)*(6*partBudget x r) := by
    push_cast
    ring
  rw [bound]
  apply collect (U:=U) pos _ (mul_nonneg (by norm_num) (budget_pos hr hn G))
    (slope_pos _ _ _ _ _) _ (by rwa [size])
  · intro Z h
    obtain ⟨inc,t⟩ := mem_powersetCard.mp h
    have iz : i ∉ Z := fun e => (mem_sdiff.mp (inc e)).2 (by simp)
    have jz : j ∉ Z := fun e => (mem_sdiff.mp (inc e)).2 (by simp)
    apply le_trans _ (forced_gradient hr hn G a ne ia ja t iz jz)
    apply total_le
    intro σ
    unfold paidBy admissibleSlope gradient
    split_ifs <;> first | exact le_rfl | exact abs_nonneg _
  · intro σ h
    unfold admissibleSlope at h
    split at h
    · rename_i off
      apply many_quiet hr hn hp _ (by rw [card_map,size])
      obtain ⟨p,hp'⟩ := σ.surjective z
      refine mem_map.mpr ⟨p,mem_sdiff.mpr ⟨mem_univ _,?_⟩,hp'⟩
      intro q
      rcases mem_insert.mp q with pi|pj
      · subst p; exact off.1 hp'.symm
      · exact off.2 (hp'.symm.trans (congrArg σ (mem_singleton.mp pj)))
    · exact (lt_irrefl _ h).elim


#print axioms Four.LP.slope_cost

end LP
end Four
