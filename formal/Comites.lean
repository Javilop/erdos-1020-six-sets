import Parametros
import ParesHM

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


variable {L M E D A B S T : Edge n} {c d i j : Fin n} {F : Family n}

noncomputable def council (L S : Edge n) (r : ℕ) : Family n := by
  classical
  exact ((univ : Edge n).powersetCard r).filter (fun a =>
    ¬Disjoint a L ∨ 2 ≤ (a ∩ S).card)

lemma council_mem :
    A ∈ council L S r ↔ A.card = r ∧ (¬Disjoint A L ∨ 2 ≤ (A ∩ S).card) := by
  simp [council]

lemma council_short (s : Seeds L c E 3) (e : E.card = 2) :
    council L (insert c E) 3 = hybrid L c E 3 := by
  ext A
  rw [council_mem,hybrid_pair_test s e]

lemma council_three (l : L.card = 2) (sz : S.card = 3) (dis : Disjoint S L) :
    ∃ c E, Seeds L c E 3 ∧ E.card = 2 ∧ S = insert c E ∧
      council L S 3 = hybrid L c E 3 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have e : (S.erase x).card = 2 := by rw [card_erase_of_mem hx,sz]
  have s : Seeds L x (S.erase x) 3 :=
    ⟨l,disjoint_left.mp dis hx,disjoint_insert_right.mpr
      ⟨notMem_erase _ _,dis.mono_left (erase_subset _ _)⟩,le_rfl,Or.inr ⟨rfl,e⟩⟩
  exact ⟨x,_,s,e,(insert_erase hx).symm,by simpa only [insert_erase hx] using council_short s e⟩

/-- Two points in the committee can be recognized by all their
    completions. This works for committees of size three and seven. -/
lemma council_unique (hr : 2 ≤ r) (room : r + L.card + T.card ≤ n)
    (sz : 2 ≤ S.card) (e : S.card = T.card) (dis : Disjoint S L)
    (eq : council L S r = council L T r) : S = T := by
  apply eq_of_subset_of_card_le _ e.ge
  intro i hi
  by_contra no
  have another : ∃ j ∈ S, j ≠ i := by
    by_contra! h
    have low := card_le_card (show S ⊆ {i} from fun a ha => mem_singleton.mpr (h a ha))
    rw [card_singleton] at low
    omega
  obtain ⟨j,hj,ne⟩ := another
  have ys : ({i,j} : Edge n) ⊆ S := insert_subset hi (singleton_subset_iff.mpr hj)
  have count : ({i,j} : Edge n).card = 2 := by
    rw [card_insert_of_notMem (by simpa using ne.symm),card_singleton]
  let V := L ∪ T.erase j
  have fit : r + V.card ≤ n := by
    have cap : V.card ≤ _ := card_union_le _ _
    have := card_le_card (erase_subset j T)
    omega
  have skip : Disjoint ({i,j} : Edge n) V := by
    rw [show V = L ∪ T.erase j from rfl,disjoint_union_right]
    exact ⟨dis.mono_left ys,disjoint_insert_left.mpr
      ⟨fun h => no (mem_of_mem_erase h),disjoint_singleton_left.mpr (notMem_erase _ _)⟩⟩
  obtain ⟨B,h,d,b⟩ := grow (count.le.trans hr) skip fit
  have m : B ∈ council L S r := council_mem.mpr ⟨b,Or.inr
    (count.ge.trans (card_le_card (subset_inter h ys)))⟩
  rw [eq] at m
  have high := (council_mem.mp m).2.resolve_left
    (not_not.mpr (d.mono_right (show L ⊆ V from subset_union_left)))
  have cap : B ∩ T ⊆ {j} := by
    intro x h'
    obtain ⟨xb,xt⟩ := mem_inter.mp h'
    exact mem_singleton.mpr (by_contra (fun bad => disjoint_left.mp d xb
      (mem_union_right _ (mem_erase.mpr ⟨bad,xt⟩))))
  have low := card_le_card cap
  rw [card_singleton] at low
  omega

lemma council_differs (s : Seeds L c E 3) (h : E.card = 3)
    (sz : S.card = 3) (dis : Disjoint S L) (hn : 12 ≤ n) :
    council L S 3 ≠ hybrid L c E 3 := by
  intro eq
  obtain ⟨P,sub,t⟩ := exists_subset_card_eq (show 2 ≤ (S.erase c).card by
    by_cases v : c ∈ S
    · rw [card_erase_of_mem v,sz]
    · rw [erase_eq_of_notMem v,sz];decide)
  have sub' := sub.trans (erase_subset _ _)
  have guard : test L c E P := by
    apply (s.read_test hn (by omega)).mpr
    intro B b u
    rw [← eq]
    exact council_mem.mpr ⟨b,Or.inr (t.ge.trans (card_le_card (subset_inter u sub')))⟩
  rcases guard with hit|hc|ec
  · exact hit (dis.mono_left sub')
  · exact notMem_erase _ _ (sub hc.1)
  · have := card_le_card ec
    omega

#print axioms council_unique
#print axioms council_differs

end Four
