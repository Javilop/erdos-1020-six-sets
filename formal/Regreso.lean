import Doble

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {G F : Family n} {U : Edge n} {i j : Fin n} {l : ℕ}

lemma shrink_mem (ne : i ≠ j) (inc : ∀ a ∈ shift i j F, a ⊆ U) {a}
    (mem : a ∈ F) : a ⊆ U ∨ (i ∈ U ∧ i ∉ a ∧ a.erase j ⊆ U) := by
  have cmp := UV.compress_mem_compression (u := {i}) (v := {j}) mem
  rw [compress_singleton_eq i j ne] at cmp
  split at cmp
  · next cond =>
      exact Or.inr ⟨inc _ cmp (mem_insert_self _ _),cond.2,
        (subset_insert _ _).trans (inc _ cmp)⟩
  · exact Or.inl (inc _ cmp)

theorem InSpan.undo (L : Legal F r) (h : Tight r l) (ne : i ≠ j)
    (floor : (4*r-1).choose r ≤ F.card + l) (B : InSpan (shift i j F) (4*r-1)) :
    InSpan F (4*r-1) := by
  obtain ⟨U,sz,inc⟩ := B
  by_cases all : ∀ a ∈ F, a ⊆ U
  · exact ⟨U,sz,all⟩
  push Not at all
  obtain ⟨b,hb,out⟩ := all
  obtain ⟨w,bi,sub⟩ := (shrink_mem ne inc hb).resolve_left out
  have bj : j ∈ b := by
    by_contra v
    rw [erase_eq_of_notMem v] at sub
    exact out sub
  have ju : j ∉ U := fun e => out (by
    have z := insert_subset e sub
    rwa [insert_erase bj] at z)
  have miss : (U.powersetCard r \ shift i j F).card ≤ l := by
    have up : shift i j F ⊆ U.powersetCard r := fun a ha =>
      mem_powersetCard.mpr ⟨inc _ ha,(L.move ne).unif _ ha⟩
    rw [card_sdiff_of_subset up,card_powersetCard,sz,card_shift]
    omega
  refine ⟨insert j (U.erase i),?_,?_⟩
  · rw [card_insert_of_notMem (fun e => ju (mem_of_mem_erase e)),
        card_erase_add_one w,sz]
  intro a ha
  rcases shrink_mem ne inc ha with au | ⟨_,ai,e⟩
  · have ai : i ∉ a := fun x => pull_back L h ne sz miss ju w ha x (fun y => ju (au y)) hb bj bi
    exact (show a ⊆ U.erase i from fun x hx =>
      mem_erase.mpr ⟨fun v => ai (v ▸ hx),au hx⟩).trans (subset_insert _ _)
  · intro x hx
    by_cases v : x=j
    · exact mem_insert.mpr (.inl v)
    · exact mem_insert.mpr (.inr (mem_erase.mpr
        ⟨fun h => ai (h ▸ hx),e (mem_erase.mpr ⟨v,hx⟩)⟩))

lemma InSpan.undo_name {m : ℕ} (σ : Equiv.Perm (Fin n)) (B : InSpan (rename σ F) m) :
    InSpan F m := by
  obtain ⟨U,s,inc⟩ := B
  refine ⟨U.map σ.symm.toEmbedding,(card_map _).trans s,?_⟩
  intro a ha
  have sub := inc _ (mem_image_of_mem (map σ.toEmbedding) ha)
  have e := (map_subset_map (f:=σ.symm.toEmbedding)).mpr sub
  rwa [rename_back] at e

#print axioms InSpan.undo
end Four
