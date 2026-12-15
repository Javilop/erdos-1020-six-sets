import ParesHM

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {m : ℕ} {L E A B : Edge n} {c : Fin n} {F : Family n}

lemma Seeds.map (s : Seeds L c E r) (f : Fin n ↪ Fin m) :
    Seeds (L.map f) (f c) (E.map f) r := by
  constructor
  · rw [card_map,s.two]
  · rw [mem_map'];exact s.separate
  · rw [← map_insert,disjoint_map]
    exact s.away
  · exact s.rank
  · rw [card_map]
    exact s.size

lemma test_map (f : Fin n ↪ Fin m) :
    test (L.map f) (f c) (E.map f) (A.map f) ↔ test L c E A := by
  simp only [test,disjoint_map,mem_map',map_subset_map]

lemma test_mono (p : test L c E A)
    (keep : ∀ x ∈ insert c (L ∪ E), x ∈ A → x ∈ B) :
    test L c E B := by
  rcases p with hit|⟨ca,d⟩|sub
  · obtain ⟨x,xa,xl⟩ := not_disjoint_iff.mp hit
    exact Or.inl (not_disjoint_iff.mpr ⟨x,keep x
      (mem_insert_of_mem (mem_union_left _ xl)) xa,xl⟩)
  · obtain ⟨x,xa,xe⟩ := not_disjoint_iff.mp d
    exact Or.inr (Or.inl ⟨keep _ (mem_insert_self _ _) ca,not_disjoint_iff.mpr
      ⟨x,keep _ (mem_insert_of_mem (mem_union_right _ xe)) xa,xe⟩⟩)
  · exact Or.inr (Or.inr fun _ he =>
      keep _ (mem_insert_of_mem (mem_union_right _ he)) (sub he))

lemma rename_mem (σ : Equiv.Perm (Fin n)) :
    A.map σ.toEmbedding ∈ rename σ F ↔ A ∈ F :=
  by
    constructor
    · intro h
      obtain ⟨a,ha,eq⟩ := mem_image.mp h
      exact map_injective σ.toEmbedding eq ▸ ha
    · exact fun h => mem_image_of_mem _ h

lemma rename_cancel (σ : Equiv.Perm (Fin n)) (F : Family n) :
    rename σ.symm (rename σ F) = F := by
  unfold rename
  rw [image_image]
  change image (fun a : Edge n => (a.map σ.toEmbedding).map σ.symm.toEmbedding) F = F
  simp only [rename_back,image_id']

theorem Mixed.names (σ : Equiv.Perm (Fin n)) (h : Mixed F r) : Mixed (rename σ F) r := by
  obtain ⟨L,c,E,s,rfl⟩ := h
  refine ⟨_,_,_,s.map σ.toEmbedding,?_⟩
  ext a
  obtain ⟨v,rfl⟩ : ∃ v : Edge n, v.map σ.toEmbedding = a :=
    ⟨a.map σ.symm.toEmbedding,rename_back σ.symm a⟩
  rw [rename_mem,hybrid_mem,hybrid_mem,card_map,test_map]

lemma Mixed.restore (σ : Equiv.Perm (Fin n)) (h : Mixed (rename σ F) r) : Mixed F r := by
  have hh := h.names σ.symm
  rwa [rename_cancel] at hh

lemma missing_last {a : Edge (n+1)} (h : Fin.last n ∉ a) :
    ∃ b : Edge n, b.map Fin.castSuccEmb = a := by
  let b := (univ : Edge n).filter (fun i => i.castSucc ∈ a)
  refine ⟨b,?_⟩
  ext t
  induction t using Fin.lastCases with
  | last => simp [h]
  | cast i =>
    change Fin.castSuccEmb i ∈ b.map Fin.castSuccEmb ↔ _
    rw [mem_map']
    simp [b]

lemma Game.use_deletion {H : Family (n+1)} (G : Game H r)
    {S : Edge (n+1)} (small : S.card + r + 1 ≤ n+1) {a : Edge (n+1)} (ha : a ∈ H) :
    ∃ b ∈ part H false, ∀ x ∈ S, x ∈ b.map Fin.castSuccEmb → x ∈ a := by
  have aux {w : Edge (n+1)} (hw : w ∈ H) (abs : Fin.last n ∉ w)
      (cov : ∀ x ∈ S, x ∈ w → x ∈ a) :
      ∃ b ∈ part H false, ∀ x ∈ S, x ∈ b.map Fin.castSuccEmb → x ∈ a := by
    obtain ⟨b,rfl⟩ := missing_last abs
    exact ⟨b,mem_part.mpr hw,cov⟩
  by_cases last : Fin.last n ∈ a
  · have u := card_union_le S a
    have e := G.uniform _ ha
    obtain ⟨i,_,fresh⟩ := not_subset.mp (show ¬ (univ : Edge (n+1)) ⊆ S ∪ a by
      intro h
      have := card_le_card h
      rw [card_univ,Fintype.card_fin] at this
      omega)
    have ia : i ∉ a := fun h => fresh (mem_union_right _ h)
    have il := lt_of_le_of_ne (Fin.le_last i) (fun d => ia (d.symm ▸ last))
    apply aux (G.sh i _ il a ha last ia)
    · simp [il.ne.symm]
    · intro x xs xh
      exact mem_of_mem_erase ((mem_insert.mp xh).resolve_left
        (fun h => fresh (mem_union_left _ (h ▸ xs))))
  exact aux ha last (fun _ _ h => h)

#print axioms Mixed.names
#print axioms Game.use_deletion

end Four
