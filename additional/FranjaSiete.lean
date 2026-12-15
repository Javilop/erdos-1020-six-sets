import TripleBloque
import EnlaceDoble

open Finset Erdos1020Proof
namespace Four.Next
variable {n r : ℕ} {F : Family n}
set_option maxHeartbeats 1500000
set_option Elab.async false

def strip (n l : ℕ) := segment n l \ segment n 3

theorem strip_count {l : ℕ} (a : 3 ≤ l) (b : l ≤ n) : (strip n l).card = l-3 := by
  unfold strip
  rw [card_sdiff_of_subset,segment_count b,segment_count (by omega : 3 ≤ n)]
  exact fun _ hx => segment_mem.mpr ((segment_mem.mp hx).trans_le a)

theorem strip_mem {i : Fin n} {l : ℕ} : i ∈ strip n l ↔ 3 ≤ i.val ∧ i.val < l := by
  rw [strip,mem_sdiff,segment_mem,segment_mem]
  omega

theorem strip_away (l : ℕ) : Disjoint (strip n l) (segment n 3) :=
  disjoint_left.mpr fun _ h q => Nat.not_lt_of_le (strip_mem.mp h).1 (segment_mem.mp q)

/-- If an exterior member misses i, then every member of the first
    exterior (r+1)-point layer missing a later point is present. -/
theorem fill_strip {i j : Fin n} {a : Edge n} (G : Game F r)
    (room : r+4 ≤ n) (ha : a ∈ outs F) (miss : i ∉ a)
    (big : 3 ≤ i.val) (ord : i.val ≤ j.val) (hj : j.val < r+4) :
    (strip n (r+4)).erase j ∈ F := by
  obtain ⟨hm,he⟩ := mem_filter.mp ha
  have ha := G.uniform a hm
  let V := strip n (r+4)
  have size : (V.erase j).card = r := by
    have mem : j ∈ V := strip_mem.mpr ⟨by omega,hj⟩
    rw [card_erase_of_mem mem,show V.card = r+4-3 from strip_count (by omega) room]
    omega
  apply move_earlier G.sh a _ hm (ha.trans size.symm)
  intro t ht
  by_cases large : r+4 ≤ t
  · have top : V.erase j ⊆ segment n t := fun _ h =>
      segment_mem.mpr ((strip_mem.mp (mem_of_mem_erase h)).2.trans_le large)
    exact (occ_cap a t).trans_eq ((ha.trans size.symm).trans ((occ_subset _).mpr top).symm)
  have sub : cut a t ⊆ (strip n t).erase i := by
    intro x hx
    obtain ⟨h,m⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨fun e => miss (e ▸ h),strip_mem.mpr ⟨(empty_prefix a 3).mp he x h,m⟩⟩
  have sub' : (strip n t).erase j ⊆ cut (V.erase j) t := by
    intro x hx
    obtain ⟨ne,h⟩ := mem_erase.mp hx
    obtain ⟨lo,lt⟩ := strip_mem.mp h
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,strip_mem.mpr ⟨lo,by omega⟩⟩,lt⟩
  have cmp : ((strip n t).erase i).card ≤ ((strip n t).erase j).card := by
    by_cases v : j ∈ strip n t
    · have u : i ∈ strip n t := strip_mem.mpr ⟨big,lt_of_le_of_lt ord (strip_mem.mp v).2⟩
      rw [card_erase_of_mem u,card_erase_of_mem v]
    · rw [erase_eq_of_notMem v]
      exact card_le_card (erase_subset _ _)
  exact (card_le_card sub).trans (cmp.trans (card_le_card sub'))

/-- If all exteriors must contain the same (r-1)-set, they are few. -/
theorem sparse_full (G : Game F 7) (room : 11 ≤ n)
    (common : ∀ a ∈ outs F, strip n 9 ⊆ a) : (outs F).card ≤ n := by
  let C := strip n 9
  have sz : C.card = 6 := strip_count (by decide) (by omega)
  have sub : outs F ⊆ (univ : Edge n).image (fun x => insert x C) := by
    intro a ha
    have inc : C ⊆ a := common _ ha
    have t : a.card = 7 := G.uniform _ (mem_filter.mp ha).1
    obtain ⟨x,hx⟩ := card_eq_one.mp
      (show (a \ C).card = 1 by rw [card_sdiff_of_subset inc,t,sz])
    exact mem_image.mpr ⟨x,mem_univ _,by rw [← singleton_union,← hx,sdiff_union_of_subset inc]⟩
  exact (card_le_card sub).trans ((card_image_le).trans (by simp))

#print axioms fill_strip
#print axioms sparse_full
end Four.Next
