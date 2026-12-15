import Nombres
import Particiones

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {F : Family n} {C E : Edge n}

/-- Membership and the absence of four disjoint edges suffice, without
    any assumption on the order of the points. -/
lemma Legal.blocked (L : Legal F r) (hr : 0 < r) (h : E ∈ F) : Blocks F E := by
  intro a d p h'
  exact no_four_members L hr h (h' 0) (h' 1) (h' 2) (d 0) (d 1) (d 2)
    (p 0 1 (by decide)) (p 0 2 (by decide)) (p 1 2 (by decide))

lemma holes_rename (σ : Equiv.Perm (Fin n)) :
    (meetFamily (C.map σ.toEmbedding) r \ rename σ F).card ≤
    (meetFamily C r \ F).card := by
  rw [← rename_size (F:=meetFamily C r \ F) σ]
  apply card_le_card
  intro a ha
  obtain ⟨b,hb,eq⟩ : ∃ b : Edge n, b.map σ.toEmbedding ∈ meetFamily (C.map σ.toEmbedding) r \ rename σ F ∧ b.map σ.toEmbedding = a := by
    refine ⟨a.map σ.symm.toEmbedding,?_,rename_back σ.symm a⟩
    rw [show (a.map σ.symm.toEmbedding).map σ.toEmbedding = a from rename_back σ.symm a]
    exact ha
  rw [← eq,rename_mem]
  simpa only [mem_sdiff,meet_mem,card_map,disjoint_map,rename_mem] using hb

/-- Lemma on missing edges for an arbitrary triple. -/
theorem holes_any (L : Legal F r) (hr : 0 < r) (hn : 4*r ≤ n)
    (e : E ∈ F) (c : C.card = 3) (hd : Disjoint E C) :
    (n-r-3).choose (r-1) ≤ (meetFamily C r \ F).card := by
  obtain ⟨σ,eq⟩ := Equiv.Perm.exists_map_finset_eq C (segment n 3)
    (c.trans (segment_count (by omega)).symm)
  apply le_trans _ (holes_rename (F:=F) (C:=C) (r:=r) σ)
  rw [eq]
  have dis := (disjoint_map σ.toEmbedding).mpr hd
  rw [eq] at dis
  have b := (L.rename_to σ).blocked hr ((rename_mem σ).mpr e)
  have size : (E.map σ.toEmbedding).card = r := by rw [card_map,L.unif E e]
  have a := many_missing (k:=r-1) (by omega) dis (by omega) b
  rw [size,Nat.sub_add_cancel hr] at a
  exact a

#print axioms holes_any

end Four
