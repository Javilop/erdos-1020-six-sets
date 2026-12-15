import CensoReal
import Reparto

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}
variable {U A B C D : Edge n} {i j : Fin n}

lemma partition_exact (hr : 0 < r) (hn : 4*r = n) (G : Local x r)
    (e : size x r = ((n-1).choose r : ℝ))
    (a : A.card = r) (b : B.card = r) (c : C.card = r) (d : D.card = r)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D) :
    x A + x B + x C + x D = 3 := by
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

  have h := G.partitions hr hn e v width dis
  rw [Fin.sum_univ_four] at h
  exact h

lemma disjoint_supplements (h : 2*r + U.card ≤ n)
    (aa : A ⊆ U) (bb : B ⊆ U) (cc : C ⊆ U) (dd : D ⊆ U)
    (a : A.card = r) (b : B.card = r) (c : C.card = r) (d : D.card = r)
    (ab : Disjoint A B) (cd : Disjoint C D)
    (hr : 0 < r) (hn : 4*r = n) (G : Local x r)
    (e : size x r = ((n-1).choose r : ℝ)) :
    x A + x B = x C + x D := by
  obtain ⟨X,Y,x,y,xy,ux,uy⟩ := spare_two h
  have p := partition_exact hr hn G e a b x y ab (ux.mono_left aa) (uy.mono_left aa)
    (ux.mono_left bb) (uy.mono_left bb) xy
  have q := partition_exact hr hn G e c d x y cd (ux.mono_left cc) (uy.mono_left cc)
    (ux.mono_left dd) (uy.mono_left dd) xy
  linarith

lemma delta_step (hr : 0 < r) (hn : 4*r = n) (G : Local x r)
    (e : size x r = ((n-1).choose r : ℝ))
    (a : A.card+1=r) (b : B.card+1=r) (ne : i ≠ j)
    (ia : i ∉ A) (ja : j ∉ A) (ib : i ∉ B) (jb : j ∉ B) (ab : Disjoint A B)
    (yes : x (insert i B) = 1) (yes' : x (insert j B) = 1) :
    x (insert i A) = x (insert j A) := by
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
  have h := disjoint_supplements cap (insert_subset wi u) (insert_subset wj v)
    (insert_subset wj u) (insert_subset wi v)
    ((card_insert_of_notMem ia).trans a) ((card_insert_of_notMem jb).trans b)
    ((card_insert_of_notMem ja).trans a) ((card_insert_of_notMem ib).trans b)
    (disjoint_insert_left.mpr ⟨by simp [ne,ib],disjoint_insert_right.mpr ⟨ja,ab⟩⟩)
    (disjoint_insert_left.mpr ⟨by simp [ne.symm,jb],disjoint_insert_right.mpr ⟨ia,ab⟩⟩)
    hr hn G e
  linarith

lemma boundary_disjoint (hr : 0 < r) (hn : 4*r = n) (G : Local x r)
    (e : size x r = ((n-1).choose r : ℝ))
    (a : A.card = r) (b : B.card = r) (ab : Disjoint A B) (no : x B = 0) : x A = 1 := by
  obtain ⟨C,D,c,d,cd,uc,ud⟩ := spare_two (U:=A ∪ B) (r:=r)
    (by have := card_union_le A B; omega)
  have h := partition_exact hr hn G e a b c d ab (uc.mono_left subset_union_left)
    (ud.mono_left subset_union_left) (uc.mono_left subset_union_right)
    (ud.mono_left subset_union_right) cd
  linarith [(G.range _ a).2,(G.range _ c).2,(G.range _ d).2]

#print axioms Four.LP.partition_exact
#print axioms Four.LP.delta_step
#print axioms Four.LP.boundary_disjoint

end LP

end Four
