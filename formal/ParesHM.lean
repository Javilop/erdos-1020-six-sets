import Mixta

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {L E A : Edge n} {c : Fin n} {F : Family n}

def extra (L : Edge n) (c : Fin n) (E : Edge n) : Family n :=
  (univ \ (E ∪ insert c L)).image (fun x => insert x E)

lemma extra_mem (s : Seeds L c E 3) (e : E.card = 2) :
    A ∈ extra L c E ↔ A.card = 3 ∧ Disjoint A (insert c L) ∧ E ⊆ A := by
  constructor
  · intro a
    obtain ⟨x,h,rfl⟩ := mem_image.mp a
    have d := not_or.mp (mt mem_union.mpr (mem_sdiff.mp h).2)
    exact ⟨by rw [card_insert_of_notMem d.1,e],disjoint_insert_left.mpr ⟨d.2,s.away⟩,
      subset_insert _ _⟩
  · rintro ⟨a,d,sub⟩
    obtain ⟨x,hx⟩ := card_pos.mp
      (show 0 < (A \ E).card by rw [card_sdiff_of_subset sub,a,e];decide)
    obtain ⟨xa,xe⟩ := mem_sdiff.mp hx
    refine mem_image.mpr ⟨x,mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_⟩
    · exact mt mem_union.mp (not_or.mpr ⟨xe,disjoint_left.mp d xa⟩)
    · exact eq_of_subset_of_card_le (insert_subset xa sub)
        (by rw [card_insert_of_notMem xe,e,a])

lemma extra_count (s : Seeds L c E 3) (e : E.card = 2) :
    (extra L c E).card = n-5 := by
  rw [extra,card_image_of_injOn _,card_sdiff_of_subset (subset_univ _),
    card_union_of_disjoint s.away,card_univ,Fintype.card_fin,s.three,e]
  intro x hx y _ h
  have xe : x ∉ E := fun a => (mem_sdiff.mp hx).2 (mem_union_left _ a)
  change insert x E = insert y E at h
  exact (mem_insert.mp (h ▸ mem_insert_self x E : x ∈ insert y E)).resolve_right xe

lemma inside_hybrid (s : Seeds L c E (k+1)) :
    A ∈ meetFamily (insert c L) (k+1) \ holes L c E k ↔
      A.card = k+1 ∧ (¬Disjoint A L ∨ c ∈ A ∧ ¬Disjoint A E) := by
  rw [mem_sdiff]
  constructor
  · rintro ⟨h,no⟩
    have hn := (hole_test h s.separate s.ce).not.mp no
    rw [meet_mem,disjoint_insert_right] at h
    tauto
  · rintro h
    have hd : A ∈ meetFamily (insert c L) (k+1) := by
      rw [meet_mem,disjoint_insert_right]; tauto
    exact ⟨hd,(hole_test hd s.separate s.ce).not.mpr (by tauto)⟩

lemma hybrid_pair (s : Seeds L c E 3) (e : E.card = 2) :
    hybrid L c E 3 = extra L c E ∪ (meetFamily (insert c L) 3 \ holes L c E 2) := by
  ext a
  rw [hybrid_mem,mem_union,extra_mem s e,inside_hybrid (k:=2) s,disjoint_insert_right]
  have h : E ⊆ a → ¬ Disjoint a E := by
    intro inc dis
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < E.card by omega)
    exact disjoint_left.mp dis (inc hx) hx
  unfold test
  change _ ↔ _ ∨ a.card = 3 ∧ _
  tauto

lemma holes_pair (s : Seeds L c E 3) (e : E.card = 2) :
    (holes L c E 2).card = (n-5).choose 2 := by
  unfold holes
  rw [card_image_of_injOn _,card_powersetCard,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin,card_union_of_disjoint s.away,e,s.three]
  intro a ha b hb eq
  have avoid (v) (hv : v ∈ (univ \ (E ∪ insert c L)).powersetCard 2) : c ∉ v :=
    fun h => (mem_sdiff.mp ((mem_powersetCard.mp hv).1 h)).2
      (mem_union_right _ (mem_insert_self _ _))
  exact (erase_insert (avoid a ha)).symm.trans
    ((congrArg (fun z : Edge n => z.erase c) eq).trans (erase_insert (avoid b hb)))

lemma pair_size (s : Seeds L c E 3) (e : E.card = 2) (hn : 6 ≤ n) :
    (hybrid L c E 3).card + (n-6).choose 2 = star n 3 + 1 := by
  have dis : Disjoint (extra L c E) (meetFamily (insert c L) 3 \ holes L c E 2) := by
    exact disjoint_left.mpr fun _ h g => (meet_mem.mp (mem_sdiff.mp g).1).2
      ((extra_mem s e).mp h).2.1
  have in0 : holes L c E 2 ⊆ meetFamily (insert c L) 3 := fun _ h => hole_edge h
  have le := card_le_card in0
  rw [holes_pair s e,meet_count s.three] at le
  rw [hybrid_pair s e,card_union_of_disjoint dis,extra_count s e,card_sdiff_of_subset in0,
    meet_count s.three,holes_pair s e]
  have h := Nat.choose_succ_succ (n-6) 1
  rw [show (n-6).succ = n-5 by omega,Nat.choose_one_right,show (1:ℕ).succ=2 by rfl] at h
  omega

theorem Seeds.count (s : Seeds L c E r) (hn : r+3 ≤ n) :
    (hybrid L c E r).card + (n-(r+3)).choose (r-1) = star n r + 1 := by
  rcases s.size with e|⟨rfl,e⟩
  · cases r with
    | zero => have := s.rank;omega
    | succ k =>
      rw [s.to_hm e]
      exact hm_size s.two e s.separate s.away
  · exact pair_size s e hn

/-- The alternative model is exactly the two-out-of-three rule. -/
theorem hybrid_pair_test (s : Seeds L c E 3) (e : E.card = 2) :
    A ∈ hybrid L c E 3 ↔ A.card = 3 ∧ (¬Disjoint A L ∨ 2 ≤ (A ∩ insert c E).card) := by
  rw [hybrid_mem,test]
  apply and_congr_right
  intro _
  apply or_congr_right
  by_cases h : c ∈ A
  · have eq : A ∩ insert c E = insert c (A ∩ E) := by
      ext x
      simp only [mem_insert,mem_inter]
      by_cases x = c <;> simp_all
    rw [eq,card_insert_of_notMem (fun q => s.ce (mem_inter.mp q).2)]
    have t : E ⊆ A → ¬ Disjoint A E := by
      intro inc dis
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < E.card by omega)
      exact disjoint_left.mp dis (inc hx) hx
    rw [show (c ∈ A ∧ ¬ Disjoint A E ∨ E ⊆ A) ↔ ¬ Disjoint A E by tauto,
      not_disjoint_iff_nonempty_inter,← card_pos]
    omega
  · have eq : A ∩ insert c E = A ∩ E := by
      ext x
      by_cases x = c <;> simp_all
    rw [eq]
    simp only [h,false_and,false_or]
    constructor
    · intro sub
      rw [inter_eq_right.mpr sub,e]
    · intro le
      have u := eq_of_subset_of_card_le (show A ∩ E ⊆ E from inter_subset_right) (by omega)
      exact u ▸ (inter_subset_left : A ∩ E ⊆ A)

#print axioms Seeds.count
#print axioms hybrid_pair_test

end Four
