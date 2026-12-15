import Particiones

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {G F : Family n} {U V A B C D : Edge n} {i j : Fin n} {l : ℕ}

lemma uncovered_room (s : U.card = 4*r-1) (out : j ∉ U) (bj : j ∈ B)
    (a : A.card = r) (b : B.card = r) :
    ∃ V : Edge n, V.card = 2*r ∧ V ⊆ U ∧ Disjoint A V ∧ Disjoint B V := by
  have v := card_le_card (show insert j U ⊆ U ∪ (A ∪ B) from
    insert_subset (mem_union_right _ (mem_union_right _ bj)) (subset_union_left))
  rw [card_insert_of_notMem out] at v
  have u := card_union_le A B
  have h := card_union_add_card_inter U (A ∪ B)
  have f := card_sdiff_add_card_inter U (A ∪ B)
  obtain ⟨V,inc,sz⟩ := exists_subset_card_eq (show 2*r ≤ (U \ (A ∪ B)).card by omega)
  have d : Disjoint (A ∪ B) V := Disjoint.mono_right inc disjoint_sdiff
  exact ⟨V,sz,inc.trans sdiff_subset,Disjoint.mono_left subset_union_left d,
    Disjoint.mono_left subset_union_right d⟩

lemma unchanged {a : Edge n} (g : a ∈ shift i j F) (hi : i ∉ a) : a ∈ F := by
  exact by_contra (fun e => hi (singleton_subset_iff.mp
    (UV.le_of_mem_compression_of_notMem g e)))

lemma lift_tail (ne : i ≠ j) (ins : insert i A ∈ shift i j F) (hi : i ∉ A) :
    insert i A ∈ F ∨ insert j A ∈ F := by
  by_cases h : insert i A ∈ F
  · exact Or.inl h
  · right
    have old := UV.sup_sdiff_mem_of_mem_compression_of_notMem ins h
    convert old using 1
    ext x
    simp only [mem_insert, mem_sdiff, mem_singleton]
    by_cases xi : x=i
    · subst x
      simp [hi,ne]
    · simp [xi]

lemma cross_any (L : Legal F r) (h : Tight r l) (s : U.card = 4*r-1)
    (miss : (U.powersetCard r \ shift i j F).card ≤ l)
    (out : j ∉ U) (a : A ∈ F) (ai : i ∈ A) (b : B ∈ F) (bj : j ∈ B) :
    ¬ Disjoint A B := by
  intro ab
  obtain ⟨V,t,v,av,bv⟩ := uncovered_room s out bj (L.unif _ a) (L.unif _ b)
  obtain ⟨C,c,D,d,u,w,cd⟩ := two_left h v t miss
  have hi := disjoint_left.mp av ai
  exact no_four_members L h.pos a b (unchanged c (fun x => hi (u x)))
    (unchanged d (fun x => hi (w x))) ab (Disjoint.mono_right u av)
    (Disjoint.mono_right w av) (Disjoint.mono_right u bv) (Disjoint.mono_right w bv) cd

lemma pull_back (L : Legal F r) (h : Tight r l) (ne : i ≠ j) (s : U.card = 4*r-1)
    (miss : (U.powersetCard r \ shift i j F).card ≤ l)
    (out : j ∉ U) (inside : i ∈ U) (a : A ∈ F) (ai : i ∈ A) (aj : j ∉ A)
    (b : B ∈ F) (bj : j ∈ B) (bi : i ∉ B) : False := by
  obtain ⟨V,t,v,av,bv⟩ := uncovered_room s out bj (L.unif _ a) (L.unif _ b)
  have hi := disjoint_left.mp av ai
  obtain ⟨T,sub,mem⟩ := one_tail h v t miss inside hi
  rcases lift_tail ne mem (fun k => hi (sub k)) with x|y
  · exact cross_any L h s miss out x (mem_insert_self _ _) b bj
      (disjoint_insert_left.mpr ⟨bi,Disjoint.mono_left sub bv.symm⟩)
  · exact cross_any L h s miss out a ai y (mem_insert_self _ _)
      (disjoint_insert_left.mpr ⟨aj,Disjoint.mono_left sub av.symm⟩).symm

end Four
