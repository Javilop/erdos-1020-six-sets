import Diferencias

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

noncomputable def paidBy (Z : Edge n) (y : Relabel n → ℝ) (σ : Relabel n) : ℝ :=
  if quiet (Z.map σ.toEmbedding) then y σ else 0

noncomputable def lossAt (x : Edge n → ℝ) (A : Edge n) (σ : Relabel n) : ℝ :=
  1 - x (A.map σ.toEmbedding)

lemma lossAt_pos (G : PartitionTests x r) (a : A.card = r) (σ : Relabel n) :
    0 ≤ lossAt x A σ := sub_nonneg.mpr (G.range _ ((card_map _).trans a)).2

lemma forced_payment (hr : 0 < r) (hn : 4*r = n) (G : PartitionTests x r)
    (a : A.card = r) (z : Z.card = r) (d : Disjoint A Z) :
    permCost r (paidBy Z (lossAt x A)) ≤ partBudget x r := by
  obtain ⟨C,D,c,t,cd,uc,ud⟩ := spare_two (r:=r) (U:=A ∪ Z)
    (by have := card_union_le A Z; omega)
  rw [← slack_total hr hn x a z c t]
  apply total_le
  intro σ
  have hs := slack_pos G a z c t d (uc.mono_left subset_union_left)
    (ud.mono_left subset_union_left) (uc.mono_left subset_union_right)
    (ud.mono_left subset_union_right) cd σ
  unfold paidBy
  split
  · rename_i h
    have e := G.zero _ ((card_map _).trans z) h
    have h1 := (G.range (C.map σ.toEmbedding) ((card_map _).trans c)).2
    have h2 := (G.range (D.map σ.toEmbedding) ((card_map _).trans t)).2
    unfold lossAt slack
    linarith only [e,h1,h2]
  · exact hs

lemma forced_gradient (hr : 0 < r) (hn : 4*r = n) (G : PartitionTests x r)
    (a : A.card+1 = r) (ne : i ≠ j) (ia : i ∉ A) (ja : j ∉ A)
    (z : Z.card = r) (iz : i ∉ Z) (jz : j ∉ Z) :
    permCost r (paidBy Z (fun σ => |gradient x i j A σ|)) ≤ 6*partBudget x r := by
  let U := insert i (insert j Z)
  have room : r-1 + U.card ≤ n := by
    have := card_insert_le j Z
    have : U.card ≤ _ := card_insert_le i _
    omega
  obtain ⟨B,_,bu,b⟩ := grow (r:=r-1) (U:=U) (A:=∅) (by simp) (by simp) room
  have ib : i ∉ B := disjoint_left.mp bu.symm (mem_insert_self _ _)
  have jb : j ∉ B := disjoint_left.mp bu.symm (mem_insert_of_mem (mem_insert_self _ _))
  have bz := bu.mono_right (show Z ⊆ U from (subset_insert _ _).trans (subset_insert _ _))
  have i' := (card_insert_of_notMem ib).trans (show B.card+1=r by omega)
  have j' := (card_insert_of_notMem jb).trans (show B.card+1=r by omega)
  have p := forced_payment hr hn G i' z (disjoint_insert_left.mpr ⟨iz,bz⟩)
  have q := forced_payment hr hn G j' z (disjoint_insert_left.mpr ⟨jz,bz⟩)
  have t := derivative_gap hr hn G a (by omega) ne ia ja ib jb
  rw [show 6*partBudget x r=4*partBudget x r+(partBudget x r+partBudget x r) by ring]
  apply le_trans _ (add_le_add t (add_le_add p q))
  rw [← total_add,← total_add]
  apply total_le r
  intro σ
  unfold paidBy
  by_cases h : quiet (Z.map σ.toEmbedding)
  · simp only [if_pos h]
    refine (abs_le.mpr ?_)
    have d := abs_le.mp (le_refl |gradient x i j A σ - gradient x i j B σ|)
    have w := lossAt_pos G i' σ
    have w' := lossAt_pos G j' σ
    unfold gradient at d ⊢
    unfold lossAt at w w' ⊢
    constructor <;> linarith only [d.1,d.2,w,w']
  · simp only [if_neg h,add_zero]
    exact abs_nonneg _

#print axioms Four.LP.forced_payment
#print axioms Four.LP.forced_gradient

end LP

end Four
