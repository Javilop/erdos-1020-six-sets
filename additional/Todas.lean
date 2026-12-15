import NumeroOrdinario
import Unico

open Finset Erdos1020Proof
namespace Four.Next
variable {n r j m : ℕ} {S T : Edge n} {F : Family n}
set_option maxHeartbeats 0

/-- All labelled families of the given size and rank with no four pairwise
    disjoint members. No condition on the covering number. -/
noncomputable def allAt (n r m : ℕ) : Finset (Family n) := by
  classical
  exact univ.filter (fun F : Family n => Legal F r ∧ F.card = m)

lemma allAt_mem : F ∈ allAt n r m ↔ Legal F r ∧ F.card = m := by
  classical
  simp [allAt]

def via (C : Edge n) (r m : ℕ) : Finset (Family n) :=
  (meetFamily C r).powersetCard m

lemma via_mem : F ∈ via S r m ↔ F ⊆ meetFamily S r ∧ F.card = m :=
  mem_powersetCard

lemma via_hits (h : F ∈ via S r m) : Hits F S :=
  fun _ ha => (meet_mem.mp ((via_mem.mp h).1 ha)).2

/-- A point in S outside T gives at least binom(n-4,r-1) members of
    the S-family missed by T. -/
theorem triple_separation (hr : 0 < r) (s : S.card = 3) (t : T.card = 3)
    (ne : S ≠ T) :
    (n-4).choose (r-1) ≤ (meetFamily S r \ meetFamily T r).card := by
  obtain ⟨x,hx,xt⟩ : ∃ x ∈ S, x ∉ T := by
    by_contra! h
    exact ne (eq_of_subset_of_card_le (fun _ ha => h _ ha) (by omega))
  let V := (univ : Edge n) \ insert x T
  have v : V.card = n-4 := by
    rw [show V = univ \ insert x T by rfl,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,card_insert_of_notMem xt,t]
  let M := V.powersetCard (r-1)
  have no (a : Edge n) (ha : a ∈ M) : x ∉ a := by
    intro m
    exact (mem_sdiff.mp ((mem_powersetCard.mp ha).1 m)).2 (mem_insert_self _ _)
  rw [← v, ← card_powersetCard]
  apply card_le_card_of_injOn (fun a => insert x a)
  · intro a ha
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ha
    refine mem_sdiff.mpr ⟨meet_mem.mpr ⟨?_,not_disjoint_iff.mpr ⟨x,mem_insert_self _ _,hx⟩⟩,?_⟩
    · rw [card_insert_of_notMem (no a ha),sz]; omega
    intro h
    apply (meet_mem.mp h).2
    apply disjoint_left.mpr
    intro u hu ut
    rcases mem_insert.mp hu with eq|a'
    · exact xt (eq ▸ ut)
    · exact (mem_sdiff.mp (sub a')).2 (mem_insert_of_mem ut)
  · intro a ha b hb eq
    simpa only [erase_insert (no a ha),erase_insert (no b hb)] using
      congrArg (fun A : Edge n => A.erase x) eq

/-- Above the two-cover threshold even the name of the covering triple
    is unique. The lower bound on size is strict. -/
theorem unique_triple (hr : 0 < r) (s : S.card = 3) (t : T.card = 3)
    (cut : star n r < m + (n-4).choose (r-1)) (h : F ∈ via S r m)
    (k : F ∈ via T r m) : S = T := by
  by_contra ne
  obtain ⟨sub,sz⟩ := via_mem.mp h
  have a := triple_separation hr s t ne
  have b : (meetFamily S r \ meetFamily T r).card ≤ (meetFamily S r \ F).card := by
    apply card_le_card
    intro e he
    obtain ⟨u,v⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨u,fun he' => v ((via_mem.mp k).1 he')⟩
  rw [card_sdiff_of_subset sub,meet_count s,sz] at b
  have le := card_le_card sub
  rw [meet_count s,sz] at le
  omega

/-- A count identity valid for any positive rank. -/
theorem split_count (hr : 0 < r) (hn : 3 ≤ n)
    (cut : star n r < m + (n-4).choose (r-1)) :
    (allAt n r m).card = n.choose 3 * (star n r).choose m + (restrictedLayer n r m).card := by
  classical
  let W := (univ : Edge n).powersetCard 3
  let f := fun S : Edge n => via S r m
  have three {S} (s : S ∈ W) : S.card = 3 := (mem_powersetCard.mp s).2
  have pair : (↑W : Set (Edge n)).PairwiseDisjoint f := by
    intro S s T t ne
    exact disjoint_left.mpr (fun _ a b => ne (unique_triple hr (three s) (three t) cut a b))
  have ds : Disjoint (W.biUnion f) (restrictedLayer n r m) := by
    apply disjoint_left.mpr
    intro F a b
    obtain ⟨S,u,v⟩ := mem_biUnion.mp a
    exact (restricted_mem.mp b).2.1 S (three u).le (via_hits v)
  have union : allAt n r m = W.biUnion f ∪ restrictedLayer n r m := by
    ext F
    rw [allAt_mem,mem_union,mem_biUnion,restricted_mem]
    constructor
    · rintro ⟨L,sz⟩
      by_cases cover : LargeCover F
      · exact Or.inr ⟨L,cover,sz⟩
      obtain ⟨S,h,H⟩ := (large_iff hn).mp cover
      exact Or.inl ⟨S,mem_powersetCard.mpr ⟨subset_univ _,h⟩,
        via_mem.mpr ⟨fun a ha => meet_mem.mpr ⟨L.unif _ ha,H a ha⟩,sz⟩⟩
    rintro (⟨S,s,v⟩|⟨L,_,sz⟩)
    · obtain ⟨sub,sz⟩ := via_mem.mp v
      refine ⟨⟨fun a ha => (meet_mem.mp (sub ha)).1,?_⟩,sz⟩
      rintro ⟨A,b,u,d⟩
      exact (meetFamily_good (r:=r) (three s)).free ⟨A,b.trans sub,u,d⟩
    · exact ⟨L,sz⟩
  rw [union,card_union_of_disjoint ds,card_biUnion pair]
  congr 1
  calc
    _ = ∑ _ ∈ W, (star n r).choose m := by
      apply sum_congr rfl
      intro S s
      change ((meetFamily S r).powersetCard m).card = _
      rw [card_powersetCard,meet_count (three s)]
    _ = _ := by simp [sum_const,W,card_powersetCard]

#print axioms triple_separation
#print axioms unique_triple
#print axioms split_count
end Four.Next
