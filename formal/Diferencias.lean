import Holgura

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

noncomputable def gradient (x : Edge n → ℝ) (i j : Fin n) (A : Edge n) (σ : Relabel n) : ℝ :=
  x ((insert i A).map σ.toEmbedding) - x ((insert j A).map σ.toEmbedding)

lemma total_triangle (r : ℕ) {f g h : Relabel n → ℝ} (t : ∀ σ, f σ ≤ g σ + h σ) :
    permCost r f ≤ permCost r g + permCost r h := by
  rw [← total_add]
  exact total_le r t

lemma adjacent_difference (hr : 0 < r) (hn : 4*r = n) (G : PartitionTests x r)
    (a : A.card+1=r) (b : B.card+1=r) (ne : i ≠ j)
    (ia : i ∉ A) (ja : j ∉ A) (ib : i ∉ B) (jb : j ∉ B) (ab : Disjoint A B) :
    permCost r (fun σ => |gradient x i j A σ - gradient x i j B σ|) ≤ 2*partBudget x r := by
  let W := insert i (insert j (A ∪ B))
  have cap : 2*r + W.card ≤ n := by
    have := card_union_le A B
    have := card_insert_le j (A ∪ B)
    have h : W.card ≤ _ := card_insert_le i _
    omega
  have wi : i ∈ W := mem_insert_self _ _
  have wj : j ∈ W := mem_insert_of_mem (mem_insert_self _ _)
  have sub : A ∪ B ⊆ W := (subset_insert _ _).trans (subset_insert _ _)
  have u := subset_union_left.trans sub
  have v := subset_union_right.trans sub

  obtain ⟨C,D,c,d,cd,wc,wd⟩ := spare_two cap
  have ai := (card_insert_of_notMem ia).trans a
  have aj := (card_insert_of_notMem ja).trans a
  have bi := (card_insert_of_notMem ib).trans b
  have bj := (card_insert_of_notMem jb).trans b
  have l := slack_pos G ai bj c d
    (disjoint_insert_left.mpr ⟨by simp [ne,ib],disjoint_insert_right.mpr ⟨ja,ab⟩⟩)
    (wc.mono_left (insert_subset wi u)) (wd.mono_left (insert_subset wi u))
    (wc.mono_left (insert_subset wj v)) (wd.mono_left (insert_subset wj v)) cd
  have t := slack_pos G aj bi c d
    (disjoint_insert_left.mpr ⟨by simp [ne.symm,jb],disjoint_insert_right.mpr ⟨ia,ab⟩⟩)
    (wc.mono_left (insert_subset wj u)) (wd.mono_left (insert_subset wj u))
    (wc.mono_left (insert_subset wi v)) (wd.mono_left (insert_subset wi v)) cd
  rw [two_mul]
  calc
    _ ≤ permCost r (slack x (insert i A) (insert j B) C D) +
        permCost r (slack x (insert j A) (insert i B) C D) := by
      apply total_triangle r
      intro σ
      have l' := l σ
      have t' := t σ
      unfold slack at l' t' ⊢
      unfold gradient
      apply abs_le.mpr
      constructor <;> linarith only [l',t']
    _ = _ := by rw [slack_total hr hn x ai bj c d,slack_total hr hn x aj bi c d]

/-- Passing through a third support gives this estimate without the
    disjointness assumption on the two supports. -/
theorem derivative_gap (hr : 0 < r) (hn : 4*r = n) (G : PartitionTests x r)
    (a : A.card+1=r) (b : B.card+1=r) (ne : i ≠ j)
    (ia : i ∉ A) (ja : j ∉ A) (ib : i ∉ B) (jb : j ∉ B) :
    permCost r (fun σ => |gradient x i j A σ - gradient x i j B σ|) ≤ 4*partBudget x r := by
  let W := insert i (insert j (A ∪ B))
  have cap : r-1 + W.card ≤ n := by
    have := card_union_le A B
    have := card_insert_le j (A ∪ B)
    have h : W.card ≤ _ := card_insert_le i _
    omega
  obtain ⟨C,_,cw,c⟩ := grow (r:=r-1) (U:=W) (A:=∅) (by simp) (by simp) (by omega)
  have ic : i ∉ C := disjoint_left.mp cw.symm (mem_insert_self _ _)
  have jc : j ∉ C := disjoint_left.mp cw.symm (mem_insert_of_mem (mem_insert_self _ _))
  have sub : A ∪ B ⊆ W := (subset_insert _ _).trans (subset_insert _ _)
  have ac := cw.symm.mono_left (subset_union_left.trans sub)
  have bc := cw.symm.mono_left (subset_union_right.trans sub)
  have t := adjacent_difference hr hn G a (by omega) ne ia ja ic jc ac
  have t' := adjacent_difference hr hn G (by omega) b ne ic jc ib jb bc.symm
  have e := add_le_add t t'
  rw [show 4*partBudget x r=2*partBudget x r+2*partBudget x r by ring]
  apply le_trans _ e
  apply total_triangle r
  intro σ
  exact abs_sub_le _ _ _

#print axioms Four.LP.adjacent_difference
#print axioms Four.LP.derivative_gap

end LP

end Four
