import MaxHM

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


variable {F : Family n} {U A : Edge n}

def seven (n r : ℕ) : Family n :=
  ((univ : Edge n).powersetCard r).filter (fun a => 2 ≤ occ a 7)

lemma in_seven : A ∈ seven n r ↔ A.card = r ∧ 2 ≤ occ A 7 := by
  simp [seven]

lemma cut_is (A : Edge n) (t : ℕ) : cut A t = A ∩ segment n t := by
  ext x
  simp [cut]

lemma seven_ok (hr : 2 ≤ r) (hn : 7 ≤ n) (large : r+3 ≤ n) :
    Legal (seven n r) r ∧ LargeCover (seven n r) := by
  have sev : (segment n 7).card = 7 := segment_count hn
  refine ⟨⟨fun _ h => (in_seven.mp h).1,?_⟩,?_⟩
  · rintro ⟨M,sub,sz,ds⟩
    have d : (↑M : Set (Edge n)).PairwiseDisjoint (fun a => cut a 7) :=
      fun _ h _ j ne => Disjoint.mono (filter_subset _ _) (filter_subset _ _) (ds h j ne)
    have inc : M.biUnion (fun a => cut a 7) ⊆ segment n 7 := by
      intro x hx
      obtain ⟨a,_,he⟩ := mem_biUnion.mp hx
      exact segment_mem.mpr (mem_filter.mp he).2
    have h := card_le_card inc
    rw [card_biUnion d,sev] at h
    have high : ∑ _ ∈ M, (2:ℕ) ≤ ∑ a ∈ M, (cut a 7).card :=
      sum_le_sum fun _ ha => (in_seven.mp (sub ha)).2
    simp only [sum_const,smul_eq_mul,sz] at high
    exact absurd (high.trans h) (by decide)
  · intro U u cov
    have lo := le_card_sdiff U (segment n 7)
    obtain ⟨B,hB,b⟩ := exists_subset_card_eq
      (show 2 ≤ (segment n 7 \ U).card by omega)
    have ds : Disjoint B U := disjoint_left.mpr fun _ h => (mem_sdiff.mp (hB h)).2
    obtain ⟨A,inc,d,s⟩ := grow (r:=r) (by omega) ds (by omega)
    have less : B ⊆ cut A 7 := fun _ h =>
      mem_filter.mpr ⟨inc h,segment_mem.mp (mem_sdiff.mp (hB h)).1⟩
    exact cov A (in_seven.mpr ⟨s,b.ge.trans (card_le_card less)⟩) d

def sevenSize (n r : ℕ) := n.choose r - ((n-7).choose r + 7*(n-7).choose (r-1))

lemma seven_count (hn : 7 ≤ n) :
    (seven n (k+1)).card = sevenSize n (k+1) := by
  let S := segment n 7
  let U := (univ : Edge n) \ S
  let V := (univ : Edge n).powersetCard (k+1)
  let W := V.filter (fun a => ¬ 2 ≤ occ a 7)
  let one (x : Fin n) := (U.powersetCard k).image (insert x)
  have ss : S.card = 7 := segment_count hn
  have us : U.card = n-7 := by
    unfold U; rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,ss]
  have avoid {x} (hx : x ∈ S) {a} (h : a ∈ U.powersetCard k) : x ∉ a :=
    fun m => (mem_sdiff.mp ((mem_powersetCard.mp h).1 m)).2 hx
  have local_count (x) (hx : x ∈ S) : (one x).card = (n-7).choose k := by
    unfold one
    rw [card_image_of_injOn _,card_powersetCard,us]
    intro a ha b hb eq
    exact (erase_insert (avoid hx ha)).symm.trans
      ((congrArg (fun z : Edge n => z.erase x) eq).trans (erase_insert (avoid hx hb)))
  have single {a} {x} (hx : x ∈ S) (h : a ∈ one x) :
      a.card = k+1 ∧ a ∩ S = {x} := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    refine ⟨by rw [card_insert_of_notMem (avoid hx hb),(mem_powersetCard.mp hb).2],?_⟩
    ext y
    constructor
    · intro hy
      obtain ⟨h0,h1⟩ := mem_inter.mp hy
      exact mem_singleton.mpr ((mem_insert.mp h0).resolve_right (avoid h1 hb))
    · intro hy
      rw [mem_singleton.mp hy]
      exact mem_inter.mpr ⟨mem_insert_self _ _,hx⟩
  have zero {a} : a ∈ U.powersetCard (k+1) ↔ a.card = k+1 ∧ a ∩ S = ∅ := by
    rw [mem_powersetCard,←disjoint_iff_inter_eq_empty,and_comm]
    simp [U,subset_iff,disjoint_left]
  have union : W = U.powersetCard (k+1) ∪ S.biUnion one := by
    ext a
    have id : occ a 7 = (a ∩ S).card := congrArg Finset.card (cut_is a 7)
    simp only [W,V,mem_filter,mem_powersetCard,subset_univ,true_and,id,mem_union,mem_biUnion]
    rw [show (a ⊆ U ∧ a.card = k+1) ↔ _ from (mem_powersetCard.symm.trans zero)]
    constructor
    · rintro ⟨e,hl⟩
      by_cases sm : a ∩ S = ∅
      · exact Or.inl ⟨e,sm⟩
      · have p := card_pos.mpr (nonempty_of_ne_empty sm)
        obtain ⟨x,hx⟩ := card_eq_one.mp (show (a ∩ S).card = 1 by omega)
        have both := mem_inter.mp (show x ∈ a ∩ S by rw [hx];simp)
        refine Or.inr ⟨x,both.2,mem_image.mpr
          ⟨a.erase x,mem_powersetCard.mpr ⟨?_,?_⟩,insert_erase both.1⟩⟩
        · intro y hy
          obtain ⟨ne,m⟩ := mem_erase.mp hy
          refine mem_sdiff.mpr ⟨mem_univ _,fun s => ne ?_⟩
          exact mem_singleton.mp (hx ▸ mem_inter.mpr ⟨m,s⟩)
        · rw [card_erase_of_mem both.1,e,Nat.add_sub_cancel]
    · rintro (⟨e,h⟩|⟨x,hx,z⟩)
      · exact ⟨e,by rw [h,card_empty];decide⟩
      · obtain ⟨e,h⟩ := single hx z
        exact ⟨e,by rw [h,card_singleton];decide⟩
  have sep : (↑S : Set (Fin n)).PairwiseDisjoint one := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro a ha hb
    exact ne (singleton_injective ((single hx ha).2.symm.trans (single hy hb).2))
  have ds : Disjoint (U.powersetCard (k+1)) (S.biUnion one) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hb
    have e := (zero.mp ha).2
    rw [(single hx h).2] at e
    simp at e
  have sz : W.card = (n-7).choose (k+1) + 7*(n-7).choose k := by
    rw [union,card_union_of_disjoint ds,card_powersetCard,us,card_biUnion sep,
      sum_const_nat local_count,ss]
  have v := card_filter_add_card_filter_not (s:=V) (fun a => 2 ≤ occ a 7)
  change (seven n (k+1)).card + W.card = V.card at v
  rw [sz,show V.card = n.choose (k+1) by simp [V,card_powersetCard]] at v
  unfold sevenSize
  rw [Nat.add_sub_cancel]
  omega

end Four
