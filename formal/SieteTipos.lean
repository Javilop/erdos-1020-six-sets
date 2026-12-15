import Vecinos
import Siete

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {M F : Family n} {U A B C S : Edge n} {i j : Fin n}

def TwoOfSeven (F : Family n) (r : ℕ) :=
  ∃ S : Edge n, S.card = 7 ∧ ∀ a : Edge n, a ∈ F ↔ a.card = r ∧ 2 ≤ (a ∩ S).card

lemma seven_type (hn : 7 ≤ n) : TwoOfSeven (seven n r) r := by
  refine ⟨_,segment_count hn,fun a => ?_⟩
  rw [in_seven,occ,cut_is]

lemma TwoOfSeven.names (σ : Equiv.Perm (Fin n)) (h : TwoOfSeven F r) :
    TwoOfSeven (rename σ F) r := by
  obtain ⟨S,sz,rule⟩ := h
  refine ⟨S.map σ.toEmbedding,(card_map _).trans sz,?_⟩
  intro a
  obtain ⟨v,rfl⟩ : ∃ v : Edge n, v.map σ.toEmbedding = a :=
    ⟨a.map σ.symm.toEmbedding,rename_back σ.symm a⟩
  rw [rename_mem,rule,card_map,← map_inter,card_map]

lemma TwoOfSeven.restore (σ : Equiv.Perm (Fin n)) (h : TwoOfSeven (rename σ F) r) :
    TwoOfSeven F r := by
  have hh := h.names σ.symm
  rwa [rename_cancel] at hh

lemma TwoOfSeven.standard (h : TwoOfSeven F r) (hn : 7 ≤ n) :
    ∃ σ : Equiv.Perm (Fin n), rename σ F = seven n r := by
  obtain ⟨S,sz,rule⟩ := h
  obtain ⟨σ,e⟩ := Equiv.Perm.exists_map_finset_eq S (segment n 7)
    (sz.trans (segment_count hn).symm)
  refine ⟨σ,?_⟩
  ext a
  obtain ⟨v,rfl⟩ : ∃ v : Edge n, v.map σ.toEmbedding = a :=
    ⟨a.map σ.symm.toEmbedding,rename_back σ.symm a⟩
  rw [rename_mem,rule,in_seven,occ,cut_is,← e,card_map,← map_inter,card_map]

lemma insert_inter_count (ia : i ∉ A) (S : Edge n) :
    (insert i A ∩ S).card = (A ∩ S).card + if i ∈ S then 1 else 0 := by
  by_cases h : i ∈ S
  · have eq : insert i A ∩ S = insert i (A ∩ S) := by
      ext x
      by_cases x=i <;> simp_all
    rw [eq,card_insert_of_notMem (fun a => ia (mem_inter.mp a).1),if_pos h]
  · have eq : insert i A ∩ S = A ∩ S := by
      ext x
      by_cases x=i <;> simp_all
    rw [eq,if_neg h,Nat.add_zero]

lemma var_seven (rule : ∀ a : Edge n, a ∈ M ↔ a.card = r ∧ 2 ≤ (a ∩ S).card)
    (v : Variable M r i j A) :
    i ∈ S ∧ j ∉ S ∧ (A ∩ S).card = 1 := by
  have x := ((rule _).mp v.yes).2
  have y : ¬2 ≤ (insert j A ∩ S).card := fun h =>
    v.no ((rule _).mpr ⟨(card_insert_of_notMem v.right).trans v.width,h⟩)
  rw [insert_inter_count v.left] at x
  rw [insert_inter_count v.right] at y
  split_ifs at x y <;> first | omega | exact ⟨by assumption,by assumption,by omega⟩

lemma fresh_special (sz : S.card = 7)
    (rule : ∀ a : Edge n, a ∈ M ↔ a.card = r ∧ 2 ≤ (a ∩ S).card)
    (v : Variable M r i j A) (w : Variable M r i j B) :
    4 ≤ (S \ banned i j A B).card := by
  obtain ⟨ispecial,js,as'⟩ := var_seven rule v
  obtain ⟨_,_,bs⟩ := var_seven rule w
  have sub : banned i j A B ∩ S ⊆ insert i ((A ∩ S) ∪ (B ∩ S)) := by
    intro x hx
    obtain ⟨xu,xs⟩ := mem_inter.mp hx
    rcases mem_banned.mp xu with rfl|rfl|xa|xb
    · exact mem_insert_self _ _
    · exact (js xs).elim
    · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨xa,xs⟩))
    · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨xb,xs⟩))
  have := card_le_card sub
  have := card_union_le (A ∩ S) (B ∩ S)
  have := card_insert_le i ((A ∩ S) ∪ (B ∩ S))
  have q := card_sdiff_add_card_inter S (banned i j A B)
  rw [inter_comm] at q
  omega

#print axioms fresh_special

end Four
