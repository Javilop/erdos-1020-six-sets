import Ancla
import TercioReal

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

noncomputable def insideLoss (x : Edge n → ℝ) (A : Edge n) : ℝ := 1 - x A
noncomputable def regularLoss (x : Edge n → ℝ) (A : Edge n) : ℝ :=
  if band4 n ⊆ A then 0 else insideLoss x A
noncomputable def freeRow (x : Edge n → ℝ) (Z A : Edge n) : ℝ :=
  if quiet Z then regularLoss x A else 0

/-- At the partition size only the box bounds, zero weights for
    fourfold lists, and the sums on partitions are needed. -/
structure PartitionTests (x : Edge n → ℝ) (r : ℕ) : Prop where
  range : ∀ a, a.card = r → 0 ≤ x a ∧ x a ≤ 1
  zero : ∀ Z, Z.card = r → quiet Z → x Z = 0
  at_most : ∀ V : Fin 4 → Edge n, (∀ i, (V i).card = r) →
    (∀ i j, i ≠ j → Disjoint (V i) (V j)) → ∑ i, x (V i) ≤ 3

lemma regular_pos (G : PartitionTests x r) (s : A.card = r) : 0 ≤ regularLoss x A := by
  unfold regularLoss insideLoss
  split
  · exact le_rfl
  · exact sub_nonneg.mpr (G.range _ s).2

lemma row_le (G : PartitionTests x r) (s : A.card = r) (Z : Edge n) :
    freeRow x Z A ≤ insideLoss x A := by
  have h : 0 ≤ insideLoss x A := sub_nonneg.mpr (G.range _ s).2
  unfold freeRow regularLoss
  split_ifs <;> first | exact h | exact le_rfl

lemma quiet_zero (G : Local x r) (s : Z.card = r) (c : quiet Z) : x Z = 0 := by
  have fit : Fits Z Z Z Z := by
    intro t ht
    have := c t ht
    omega
  have h := G.avoid _ _ _ _ s s s s fit
  simp only [insert_eq_of_mem (mem_singleton_self Z),sum_singleton] at h
  linarith [(G.range _ s).1]


theorem Local.toTests (G : Local x r) : PartitionTests x r :=
  ⟨G.range,fun _ s q => quiet_zero G s q,G.at_most⟩

#print axioms Four.LP.Local.toTests

lemma split_le (G : PartitionTests x r) (s : Z.card = r) (a : Fin 3 → Edge n)
    (out : ∀ i, a i ⊆ univ \ Z) (u : ∀ i, (a i).card = r)
    (d : ∀ i j, i ≠ j → Disjoint (a i) (a j)) :
    x Z ≤ ∑ j, insideLoss x (a j) := by
  let v : Fin 4 → Edge n := Fin.cons Z a
  have all (j : Fin 4) : (v j).card = r := by
    cases j using Fin.cases
    · exact s
    · exact u _
  have off (j : Fin 3) : Disjoint (a j) Z :=
    disjoint_left.mpr fun _ h => (mem_sdiff.mp ((out j) h)).2
  have apart (j k : Fin 4) (ne : j ≠ k) : Disjoint (v j) (v k) := by
    cases j using Fin.cases <;> cases k using Fin.cases
    · exact (ne rfl).elim
    · exact (off _).symm
    · exact off _
    · exact d _ _ (fun h => ne (congrArg Fin.succ h))
  have h := G.at_most v all apart
  rw [Fin.sum_univ_succ] at h
  change x Z + ∑ j, x (a j) ≤ 3 at h
  simp only [insideLoss,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,
    Nat.cast_ofNat]
  linarith only [h]

#print axioms Four.LP.quiet_zero
#print axioms Four.LP.split_le

end LP

end Four
