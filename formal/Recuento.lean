import Caracterizacion

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {U : Edge n} {F : Family n} {j : ℕ}

def trimmed (U : Edge n) (r j : ℕ) : Finset (Family n) :=
  ((U.powersetCard r).powersetCard j).image (fun T => U.powersetCard r \ T)

lemma trimmed_mem :
    F ∈ trimmed U r j ↔ F ⊆ U.powersetCard r ∧ (U.powersetCard r \ F).card = j := by
  constructor
  · intro a
    obtain ⟨T,ht,rfl⟩ := mem_image.mp a
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
    exact ⟨sdiff_subset,by rw [Finset.sdiff_sdiff_eq_self sub,sz]⟩
  · rintro ⟨sub,sz⟩
    exact mem_image.mpr ⟨_,mem_powersetCard.mpr ⟨sdiff_subset,sz⟩,Finset.sdiff_sdiff_eq_self sub⟩

lemma trimmed_count (U : Edge n) (r j : ℕ) :
    (trimmed U r j).card = (U.card.choose r).choose j := by
  unfold trimmed
  rw [card_image_iff.mpr,card_powersetCard,card_powersetCard]
  intro A ha B hb eq
  have a := (mem_powersetCard.mp ha).1
  have b := (mem_powersetCard.mp hb).1
  exact (Finset.sdiff_sdiff_eq_self a).symm.trans
    ((congrArg (fun T => U.powersetCard r \ T) eq).trans (Finset.sdiff_sdiff_eq_self b))

noncomputable def restrictedLayer (n r m : ℕ) : Finset (Family n) := by
  classical
  exact univ.filter (fun F : Family n => Legal F r ∧ LargeCover F ∧ F.card = m)

lemma restricted_mem {m : ℕ} : F ∈ restrictedLayer n r m ↔
    Legal F r ∧ LargeCover F ∧ F.card = m := by
  classical
  simp [restrictedLayer]

/-- On a labelled vertex set, every choice of the support and of j
    missing r-edges gives exactly one family, without multiplicity. -/
theorem labelled_count (hr : 3 ≤ r) (hr' : r ≤ 6) (h : Band r)
    (hj : j ≤ width r) :
    (restrictedLayer (4*r+1) r ((4*r-1).choose r - j)).card =
      (4*r+1).choose (4*r-1) * ((4*r-1).choose r).choose j := by
  obtain ⟨_,eq,_,thin,_⟩ := boundary_data hr hr'
  let W := (univ : Edge (4*r+1)).powersetCard (4*r-1)
  let f := fun U : Edge (4*r+1) => trimmed U r j
  have get {U : Edge (4*r+1)} (a : U ∈ W) {F : Family (4*r+1)} (b : F ∈ f U) :
      FewHoles U F r (width r) := by
    obtain ⟨sub,sz⟩ := trimmed_mem.mp b
    exact ⟨(mem_powersetCard.mp a).2,sub,sz.le.trans hj⟩
  have d : (↑W : Set (Edge (4*r+1))).PairwiseDisjoint f := by
    intro U u V v ne
    apply disjoint_left.mpr
    intro F a b
    exact ne ((get u a).forces (get v b) (by omega) thin)
  have e : restrictedLayer (4*r+1) r ((4*r-1).choose r - j) = W.biUnion f := by
    ext F
    rw [restricted_mem,mem_biUnion]
    constructor
    · rintro ⟨L,large,sz⟩
      obtain ⟨U,⟨a,b,_⟩,_⟩ := (h F).mp ⟨L,large,by omega⟩
      refine ⟨U,mem_powersetCard.mpr ⟨subset_univ _,a⟩,trimmed_mem.mpr ⟨b,?_⟩⟩
      rw [card_sdiff_of_subset b,card_powersetCard,a,sz]
      omega
    · rintro ⟨U,u,fm⟩
      have g := get u fm
      have large := (h F).mpr ⟨U,g,fun _ z => z.forces g (by omega) thin⟩
      obtain ⟨sub,sz⟩ := trimmed_mem.mp fm
      have le := card_le_card sub
      rw [card_sdiff_of_subset sub,card_powersetCard,g.1] at sz
      rw [card_powersetCard,g.1] at le
      exact ⟨large.1,large.2.1,by omega⟩
  rw [e,card_biUnion d]
  calc
    _ = ∑ _ ∈ W, ((4*r-1).choose r).choose j := by
      apply sum_congr rfl
      intro U u
      rw [show (f U).card = _ from trimmed_count U r j,(mem_powersetCard.mp u).2]
    _ = _ := by simp [sum_const,W,card_powersetCard]

#print axioms labelled_count

end Four
