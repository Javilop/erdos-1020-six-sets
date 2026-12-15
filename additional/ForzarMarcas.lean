import FranjaSiete
import PromedioMarcas

open Finset Erdos1020Proof
namespace Four.Next
variable {n : ℕ} {F : Family n} {a R : Edge n}
set_option maxHeartbeats 1500000
set_option Elab.async false

/-- If every exterior contains six of the first seven available points
    then it is determined by one of seven choices and one more point. -/
theorem six_in_seven (G : Game F 7) (room : 10 ≤ n)
    (hi : ∀ a ∈ outs F, 6 ≤ occ a 10) : (outs F).card ≤ 7*n := by
  let T := ((strip n 10).powersetCard 6) ×ˢ (univ : Edge n)
  have sub : outs F ⊆ T.image (fun p => insert p.2 p.1) := by
    intro a ha
    obtain ⟨m,o⟩ := mem_filter.mp ha
    obtain ⟨Y,ys,sz⟩ := exists_subset_card_eq (show 6 ≤ (cut a 10).card from hi a ha)
    have inc : Y ⊆ a := ys.trans (filter_subset _ _)
    have sub : Y ⊆ strip n 10 := by
      intro i v
      exact strip_mem.mpr ⟨(empty_prefix a 3).mp o i (inc v),(mem_filter.mp (ys v)).2⟩
    obtain ⟨x,hx⟩ := card_eq_one.mp
      (show (a \ Y).card = 1 by rw [card_sdiff_of_subset inc,G.uniform _ m,sz])
    exact mem_image.mpr ⟨(Y,x),mem_product.mpr ⟨mem_powersetCard.mpr ⟨sub,sz⟩,mem_univ _⟩,
      by change insert x Y = a; rw [← singleton_union,← hx,sdiff_union_of_subset inc]⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  unfold T
  rw [card_product,card_powersetCard,strip_count (by decide) room,card_univ,
    Fintype.card_fin,show (10-3 : ℕ).choose 6 = 7 by decide]

def fourMarks (n : ℕ) := strip n 12 \ strip n 8

theorem marks_size (room : 12 ≤ n) : (fourMarks n).card = 4 := by
  have sub : strip n 8 ⊆ strip n 12 := by
    intro x h
    obtain ⟨l,u⟩ := strip_mem.mp h
    exact strip_mem.mpr ⟨l,by omega⟩
  rw [fourMarks,card_sdiff_of_subset sub,strip_count (by decide) room,
    strip_count (by decide) (by omega)]

/-- Missing two core points forces all six tests on the last four marks. -/
theorem fill_marks (G : Game F 7) (room : 12 ≤ n) (ha : a ∈ outs F)
    (few : occ a 10 ≤ 5) (m : R ∈ (fourMarks n).powersetCard 2) :
    strip n 12 \ R ∈ F := by
  obtain ⟨hm,he⟩ := mem_filter.mp ha
  obtain ⟨ri,rs⟩ := mem_powersetCard.mp m
  have sub : R ⊆ strip n 12 := ri.trans sdiff_subset
  have size : (strip n 12 \ R).card = 7 := by
    rw [card_sdiff_of_subset sub,strip_count (by decide) room,rs]
  apply move_earlier G.sh a _ hm ((G.uniform _ hm).trans size.symm)
  intro t ht
  by_cases large : 12 ≤ t
  · have top : strip n 12 \ R ⊆ segment n t := fun _ h =>
      segment_mem.mpr ((strip_mem.mp (mem_sdiff.mp h).1).2.trans_le large)
    rw [(occ_subset _).mpr top,size]
    exact (occ_cap a t).trans_eq (G.uniform _ hm)
  have small : strip n (min t 8) ⊆ cut (strip n 12 \ R) t := by
    intro x hx
    obtain ⟨l,u⟩ := strip_mem.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨strip_mem.mpr ⟨l,by omega⟩,
      fun h => (mem_sdiff.mp (ri h)).2 (strip_mem.mpr ⟨l,by omega⟩)⟩,by omega⟩
  by_cases tiny : t < 3
  · have := prefix_limit he ht
    omega
  by_cases mid : t ≤ 10
  · have h := card_le_card small
    rw [strip_count (by omega) (by omega)] at h
    have cap := prefix_limit he ht
    have low : occ a t ≤ occ a 10 := card_le_card fun _ p =>
      mem_filter.mpr ⟨(mem_filter.mp p).1,((mem_filter.mp p).2).trans_le mid⟩
    change occ a t ≤ (cut (strip n 12 \ R) t).card
    omega
  have high : strip n t \ R ⊆ cut (strip n 12 \ R) t := by
    intro x p
    obtain ⟨h,ne⟩ := mem_sdiff.mp p
    obtain ⟨l,u⟩ := strip_mem.mp h
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨strip_mem.mpr ⟨l,by omega⟩,ne⟩,u⟩
  have lo := (le_card_sdiff R (strip n t)).trans (card_le_card high)
  rw [strip_count (by omega) ht,rs] at lo
  have inc : cut a t ⊆ cut a 10 ∪ (segment n t \ segment n 10) := by
    intro x p
    obtain ⟨h,u⟩ := mem_filter.mp p
    by_cases v : x.val < 10
    · exact mem_union_left _ (mem_filter.mpr ⟨h,v⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨segment_mem.mpr u,fun e => v (segment_mem.mp e)⟩)
  have q := (card_le_card inc).trans (card_union_le _ _)
  have sub' : segment n 10 ⊆ segment n t := fun _ u =>
    segment_mem.mpr ((segment_mem.mp u).trans_le (by omega))
  rw [card_sdiff_of_subset sub',segment_count ht,segment_count (by omega)] at q
  change (cut a 10).card ≤ 5 at few
  change (cut a t).card ≤ (cut (strip n 12 \ R) t).card
  omega

#print axioms six_in_seven
#print axioms fill_marks
end Four.Next
