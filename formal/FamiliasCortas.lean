import FamiliasLargas

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


variable {L M E D A B S T : Edge n} {c d i j : Fin n} {F : Family n}

noncomputable def shortOver (L : Edge n) (r : ℕ) : Finset (Family n) :=
  if r = 3 then ((univ \ L).powersetCard 3).image (fun S => council L S 3) else ∅

lemma short_mem (l : L.card = 2) :
    F ∈ shortOver L r ↔ ∃ c E, Seeds L c E r ∧ r = 3 ∧ E.card = 2 ∧ F = hybrid L c E r := by
  constructor
  · intro p
    unfold shortOver at p
    split at p
    · next e =>
      subst r
      obtain ⟨S,h,rfl⟩ := mem_image.mp p
      obtain ⟨a,b⟩ := away_iff.mp h
      obtain ⟨c,E,s,y,_,q⟩ := council_three l b a
      exact ⟨_,_,s,rfl,y,q⟩
    · exact (notMem_empty _ p).elim
  · rintro ⟨c,E,s,rfl,e,rfl⟩
    rw [shortOver,if_pos rfl]
    have w : Disjoint (insert c E) L :=
      disjoint_insert_left.mpr ⟨s.separate,s.el⟩
    exact mem_image.mpr ⟨_,away_iff.mpr ⟨w,by rw [card_insert_of_notMem s.ce,e]⟩,
      council_short s e⟩

lemma short_total (l : L.card = 2) (hn : 4*r ≤ n) :
    (shortOver L r).card = if r = 3 then (n-2).choose 3 else 0 := by
  by_cases q : r = 3
  · subst r
    rw [shortOver,if_pos rfl,if_pos rfl,card_image_iff.mpr,card_powersetCard,
      card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,l]
    intro S a T b eq
    obtain ⟨d,s⟩ := away_iff.mp a
    obtain ⟨_,t⟩ := away_iff.mp b
    exact council_unique (by decide : 2 ≤ 3) (by omega) (by omega) (s.trans t.symm) d eq
  · simp [shortOver,q]

noncomputable def abovePair (r : ℕ) (L : Edge n) : Finset (Family n) :=
  longOver L r ∪ shortOver L r

lemma pair_mem (l : L.card = 2) (hr : 3 ≤ r) :
    F ∈ abovePair r L ↔ ∃ c E, Seeds L c E r ∧ F = hybrid L c E r := by
  rw [abovePair,mem_union,long_over_mem l hr,short_mem l]
  constructor
  · rintro (⟨c,E,s,e,f⟩|⟨c,E,s,h,e,f⟩) <;> exact ⟨_,_,s,f⟩
  · rintro ⟨c,E,s,f⟩
    rcases s.size with e|⟨h,e⟩
    · exact Or.inl ⟨_,_,s,e,f⟩
    · exact Or.inr ⟨_,_,s,h,e,f⟩

lemma above_pair_count (l : L.card = 2) (hr : 3 ≤ r) (hn : 4*r ≤ n) :
    (abovePair r L).card = (n-2) * (n-3).choose r +
       (if r = 3 then (n-2).choose 3 else 0) := by
  have dis : Disjoint (longOver L r) (shortOver L r) := by
    refine disjoint_left.mpr ?_
    intro F a b
    obtain ⟨c,E,s,e,f⟩ := (long_over_mem l hr).mp a
    obtain ⟨d,D,t,rfl,Dsz,g⟩ := (short_mem l).mp b
    have sz : (insert d D).card = 3 := by rw [card_insert_of_notMem t.ce,Dsz]
    have skip : Disjoint (insert d D) L := disjoint_insert_left.mpr ⟨t.separate,t.el⟩
    exact council_differs s e sz skip hn ((council_short t Dsz).trans (g.symm.trans f))
  rw [abovePair,card_union_of_disjoint dis,long_total l hr hn,short_total l hn]

noncomputable def allMixed (n r : ℕ) : Finset (Family n) :=
  ((univ : Edge n).powersetCard 2).biUnion (abovePair r)

lemma mixed_mem (hr : 3 ≤ r) : F ∈ allMixed n r ↔ Mixed F r := by
  rw [allMixed,mem_biUnion]
  constructor
  · rintro ⟨L,h,p⟩
    exact ⟨L,(pair_mem (mem_powersetCard.mp h).2 hr).mp p⟩
  · rintro ⟨L,c,E,s,h⟩
    exact ⟨L,mem_powersetCard.mpr ⟨subset_univ _,s.two⟩,
      (pair_mem s.two hr).mpr ⟨c,E,s,h⟩⟩

theorem mixed_count (hr : 3 ≤ r) (hn : 4*r ≤ n) :
    (allMixed n r).card = n.choose 2 *
      ((n-2) * (n-3).choose r + (if r = 3 then (n-2).choose 3 else 0)) := by
  let W := (univ : Edge n).powersetCard 2
  have dis : (↑W : Set (Edge n)).PairwiseDisjoint (abovePair r) := by
    intro L u M v ne
    apply disjoint_left.mpr
    intro F a b
    obtain ⟨c,E,s,f⟩ := (pair_mem (mem_powersetCard.mp u).2 hr).mp a
    obtain ⟨d,D,t,g⟩ := (pair_mem (mem_powersetCard.mp v).2 hr).mp b
    exact ne (s.same_centres t hn (f.symm.trans g))
  unfold allMixed
  rw [card_biUnion dis]
  calc
    _ = ∑ _ ∈ W, ((n-2) * (n-3).choose r + (if r=3 then (n-2).choose 3 else 0)) :=
      sum_congr rfl fun _ m => above_pair_count (mem_powersetCard.mp m).2 hr hn
    _ = _ := by simp [sum_const,W,card_powersetCard]

#print axioms short_total
#print axioms mixed_count

end Four
