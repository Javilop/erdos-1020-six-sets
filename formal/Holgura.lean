import Votacion

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

abbrev Relabel (n : ℕ) := Equiv.Perm (Fin n)

noncomputable def permCost (r : ℕ) (g : Relabel n → ℝ) : ℝ :=
  (n.choose r : ℝ) * ∑ σ, g σ

noncomputable def partBudget (x : Edge n → ℝ) (r : ℕ) : ℝ :=
  (Fintype.card (Relabel n) : ℝ) * 4 * (((n-1).choose r : ℝ) - size x r)

noncomputable def slack (x : Edge n → ℝ) (A B C D : Edge n) (σ : Relabel n) : ℝ :=
  3 - (x (A.map σ.toEmbedding) + x (B.map σ.toEmbedding) +
       x (C.map σ.toEmbedding) + x (D.map σ.toEmbedding))

lemma total_le {f g : Relabel n → ℝ} (r : ℕ) (h : ∀ σ, f σ ≤ g σ) :
    permCost r f ≤ permCost r g :=
  mul_le_mul_of_nonneg_left (sum_le_sum (fun σ _ => h σ)) (Nat.cast_nonneg _)

lemma total_add (r : ℕ) (f g : Relabel n → ℝ) :
    permCost r (fun σ => f σ + g σ) = permCost r f + permCost r g := by
  simp only [permCost,sum_add_distrib,mul_add]

lemma slack_total (hr : 0 < r) (hn : 4*r = n) (x : Edge n → ℝ)
    (a : A.card = r) (b : B.card = r) (c : C.card = r) (d : D.card = r) :
    permCost r (slack x A B C D) = partBudget x r := by
  let v : Fin 4 → Edge n := Fin.cons A (Fin.cons B (Fin.cons C (fun _ => D)))
  have width (i : Fin 4) : (v i).card = r := by
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
  have t := census hr hn x v width
  simp only [Fin.sum_univ_four] at t
  change _ * ((∑ σ : Relabel n, (x (A.map σ.toEmbedding) + x (B.map σ.toEmbedding) +
    x (C.map σ.toEmbedding) + x (D.map σ.toEmbedding))) - ∑ _ : Relabel n, (3:ℝ)) = _ at t
  rw [permCost]
  simp only [slack,sum_sub_distrib,partBudget]
  linarith only [t]

lemma budget_pos (hr : 0 < r) (hn : 4*r = n) (G : PartitionTests x r) :
    0 ≤ partBudget x r := by
  let v := bunch hn
  have h (σ : Relabel n) : (∑ i, x ((v i).map σ.toEmbedding)) ≤ 3 := by
    apply G.at_most
    · intro i
      rw [card_map,bsize]
    · exact fun _ _ ne => (disjoint_map σ.toEmbedding).mpr (bdis hn ne)
  have f := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) (n.choose r))
    (sub_nonpos.mpr (sum_le_sum (s:=univ) (fun σ _ => h σ)))
  rw [census hr hn x v (bsize hn)] at f
  unfold partBudget
  linarith only [f]

lemma slack_pos (G : PartitionTests x r)
    (a : A.card = r) (b : B.card = r) (c : C.card = r) (d : D.card = r)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D) (σ : Relabel n) :
    0 ≤ slack x A B C D σ := by
  let v : Fin 4 → Edge n := Fin.cons A (Fin.cons B (Fin.cons C (fun _ => D)))
  have width (i : Fin 4) : (v i).card = r := by
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
  have dis (i j : Fin 4) (ne : i ≠ j) : Disjoint (v i) (v j) := by
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact ab
    · exact ac
    · exact ad
    · exact ab.symm
    · exact (ne rfl).elim
    · exact bc
    · exact bd
    · exact ac.symm
    · exact bc.symm
    · exact (ne rfl).elim
    · exact cd
    · exact ad.symm
    · exact bd.symm
    · exact cd.symm
    · exact (ne rfl).elim

  have w := G.at_most (fun k => (v k).map σ.toEmbedding)
    (fun k => (card_map _).trans (width k))
    (fun k l u => (disjoint_map _).mpr (dis _ _ u))
  rw [Fin.sum_univ_four] at w
  exact sub_nonneg.mpr w

#print axioms Four.LP.slack_total
#print axioms Four.LP.budget_pos
#print axioms Four.LP.slack_pos

end LP

end Four
