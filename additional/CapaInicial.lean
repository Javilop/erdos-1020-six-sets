import FranjaSiete

open Finset Erdos1020Proof
namespace Four.Next.Window
variable {n r : ℕ} {F : Family n} {a R : Edge n}
set_option maxHeartbeats 1500000
set_option Elab.async false

/-- Count a set by marking five of its first eight noncentral entries.
    The rest can avoid the three central and the five marked entries. -/
theorem few_sets (G : Game F r) (room : 11 ≤ n)
    (hi : ∀ a ∈ outs F, 5 ≤ occ a 11) :
    (outs F).card ≤ 56 * (n-8).choose (r-5) := by
  let T := (strip n 11).powersetCard 5
  let V (Y : Edge n) := ((strip n n \ Y).powersetCard (r-5)).image (fun Z => Z ∪ Y)
  have sub : outs F ⊆ T.biUnion V := by
    intro a ha
    obtain ⟨m,o⟩ := mem_filter.mp ha
    obtain ⟨Y,ys,sz⟩ := exists_subset_card_eq (show 5 ≤ (cut a 11).card from hi a ha)
    have inc : Y ⊆ a := ys.trans (filter_subset _ _)
    have sub : Y ⊆ strip n 11 := by
      intro i v
      exact strip_mem.mpr ⟨(empty_prefix a 3).mp o i (inc v),(mem_filter.mp (ys v)).2⟩
    refine mem_biUnion.mpr ⟨Y,mem_powersetCard.mpr ⟨sub,sz⟩,mem_image.mpr
      ⟨a \ Y,mem_powersetCard.mpr ⟨?_,?_⟩,sdiff_union_of_subset inc⟩⟩
    · intro i v
      obtain ⟨p,q⟩ := mem_sdiff.mp v
      exact mem_sdiff.mpr ⟨strip_mem.mpr ⟨(empty_prefix a 3).mp o i p,i.isLt⟩,q⟩
    · rw [card_sdiff_of_subset inc,G.uniform _ m,sz]
  have size : T.card = 56 := by
    rw [show T = (strip n 11).powersetCard 5 from rfl,card_powersetCard,
      strip_count (by decide) room]
    decide
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  rw [← size,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro Y hy
  obtain ⟨yc,ys⟩ := mem_powersetCard.mp hy
  have zz : Y ⊆ strip n n := fun i v =>
    strip_mem.mpr ⟨(strip_mem.mp (yc v)).1,i.isLt⟩
  refine card_image_le.trans ?_
  rw [card_powersetCard,card_sdiff_of_subset zz,strip_count (by omega) le_rfl,ys]
  exact le_of_eq (congrArg (fun x : ℕ => x.choose (r-5)) (by omega))

def marks (n r : ℕ) := strip n (r+7) \ strip n 7

/-- An exterior with at most four early points forces a whole layer. -/
theorem force_layer (G : Game F r) (room : r+7 ≤ n) (hr : 5 ≤ r) (ha : a ∈ outs F)
    (few : occ a 11 ≤ 4) (m : R ∈ (marks n r).powersetCard 4) :
    strip n (r+7) \ R ∈ F := by
  obtain ⟨hm,he⟩ := mem_filter.mp ha
  obtain ⟨ri,rs⟩ := mem_powersetCard.mp m
  have sub : R ⊆ strip n (r+7) := ri.trans sdiff_subset
  have size : (strip n (r+7) \ R).card = r := by
    rw [card_sdiff_of_subset sub,strip_count (by omega) room,rs]
    omega
  apply move_earlier G.sh a _ hm ((G.uniform _ hm).trans size.symm)
  intro t ht
  by_cases large : r+7 ≤ t
  · have top : strip n (r+7) \ R ⊆ segment n t := fun _ h =>
      segment_mem.mpr ((strip_mem.mp (mem_sdiff.mp h).1).2.trans_le large)
    rw [(occ_subset _).mpr top,size]
    exact (occ_cap a t).trans_eq (G.uniform _ hm)
  have small : strip n (min t 7) ⊆ cut (strip n (r+7) \ R) t := by
    intro x hx
    obtain ⟨l,u⟩ := strip_mem.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨strip_mem.mpr ⟨l,by omega⟩,
      fun h => (mem_sdiff.mp (ri h)).2 (strip_mem.mpr ⟨l,by omega⟩)⟩,by omega⟩
  by_cases tiny : t < 3
  · have := prefix_limit he ht
    omega
  by_cases mid : t ≤ 11
  · have h := card_le_card small
    rw [strip_count (by omega) (by omega)] at h
    have cap := prefix_limit he ht
    have low : occ a t ≤ occ a 11 := card_le_card fun _ p =>
      mem_filter.mpr ⟨(mem_filter.mp p).1,((mem_filter.mp p).2).trans_le mid⟩
    change occ a t ≤ (cut (strip n (r+7) \ R) t).card
    omega
  have high : strip n t \ R ⊆ cut (strip n (r+7) \ R) t := by
    intro x p
    obtain ⟨h,ne⟩ := mem_sdiff.mp p
    obtain ⟨l,u⟩ := strip_mem.mp h
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨strip_mem.mpr ⟨l,by omega⟩,ne⟩,u⟩
  have lo := (le_card_sdiff R (strip n t)).trans (card_le_card high)
  rw [strip_count (by omega) ht,rs] at lo
  have inc : cut a t ⊆ cut a 11 ∪ (segment n t \ segment n 11) := by
    intro x p
    obtain ⟨h,u⟩ := mem_filter.mp p
    by_cases v : x.val < 11
    · exact mem_union_left _ (mem_filter.mpr ⟨h,v⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨segment_mem.mpr u,fun e => v (segment_mem.mp e)⟩)
  have q := (card_le_card inc).trans (card_union_le _ _)
  have sub' : segment n 11 ⊆ segment n t := fun _ u =>
    segment_mem.mpr ((segment_mem.mp u).trans_le (by omega))
  rw [card_sdiff_of_subset sub',segment_count ht,segment_count (by omega)] at q
  change (cut a 11).card ≤ 4 at few
  change (cut a t).card ≤ (cut (strip n (r+7) \ R) t).card
  omega

def seed (n r : ℕ) := strip n (r+7) \ (strip n 11 \ strip n 7)

theorem plenty (G : Game F r) (room : r+7 ≤ n) (hr : 5 ≤ r)
    (large : 56 * (n-8).choose (r-5) < (outs F).card) : seed n r ∈ F := by
  have u : ¬ (∀ a ∈ outs F, 5 ≤ occ a 11) :=
    fun h => (Nat.not_le_of_lt large) (few_sets G (by omega) h)
  push Not at u
  obtain ⟨a,ma,low⟩ := u
  refine force_layer G room hr ma (by omega) (mem_powersetCard.mpr ⟨?_,?_⟩)
  · intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    obtain ⟨l,t⟩ := strip_mem.mp a
    exact mem_sdiff.mpr ⟨strip_mem.mpr ⟨l,by omega⟩,b⟩
  · have sub : strip n 7 ⊆ strip n 11 := fun _ h =>
      strip_mem.mpr ⟨(strip_mem.mp h).1,lt_trans (strip_mem.mp h).2 (by decide)⟩
    rw [card_sdiff_of_subset sub,strip_count (by decide) (by omega),strip_count (by decide) (by omega)]

#print axioms few_sets
#print axioms force_layer
#print axioms plenty
end Four.Next.Window
