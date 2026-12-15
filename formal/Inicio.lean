import Cupones
import Unico

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}

variable {F : Family n} {a : Edge n} {z : ℕ}

lemma occ_cap (a : Edge n) (t : ℕ) : occ a t ≤ a.card :=
  card_filter_le _ _

lemma occ_subset {t : ℕ} (a : Edge n) :
    occ a t = a.card ↔ a ⊆ segment n t := by
  constructor
  · intro h
    have e : cut a t = a := eq_of_subset_of_card_le (filter_subset _ _) h.ge
    intro x hx
    have hv : x ∈ cut a t := by rwa [e]
    exact segment_mem.mpr (mem_filter.mp hv).2
  · intro h
    have e : cut a t = a := by
      exact filter_true_of_mem fun x hx => segment_mem.mp (h hx)
    exact congrArg Finset.card e

lemma prefix_limit (ho : occ a 3 = 0) {t : ℕ} (ht : t ≤ n) : occ a t ≤ t-3 := by
  by_cases h : t < 3
  · have hh := (empty_prefix a t).mpr fun x hx =>
      h.le.trans ((empty_prefix a 3).mp ho x hx)
    omega
  have inc : cut a t ⊆ segment n t \ segment n 3 := by
    intro x hx
    obtain ⟨ha,hx⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨segment_mem.mpr hx,fun e =>
      Nat.not_lt_of_le ((empty_prefix a 3).mp ho x ha) (segment_mem.mp e)⟩
  have sl : segment n 3 ⊆ segment n t := fun _ hx =>
    segment_mem.mpr ((segment_mem.mp hx).trans_le (by omega))
  have card := card_le_card inc
  rw [card_sdiff_of_subset sl,segment_count ht,segment_count (by omega : 3 ≤ n)] at card
  exact card

def frozenCell (z : ℕ) : Cell := ⟨z,z⟩

lemma Game.out0 (G : Game F r) (ho : (outs F).Nonempty)
    (V : (frozenCell z).Valid n r 0)
    (bounds : ∀ i : Fin (n+1), min r (i.val-3) ≤ (frozenCell z).val ∅ i.val) :
    face n z ∈ F := by
  obtain ⟨a,ha⟩ := ho
  obtain ⟨hm,he⟩ := mem_filter.mp ha
  have h := G.uniform _ hm
  refine move_earlier G.sh a _ hm (h.trans (V.size ∅).symm) ?_
  intro t ht
  change occ a t ≤ occ ((frozenCell z).points n ∅) t
  rw [V.occ_eq ∅ t ht]
  exact (le_min ((occ_cap a t).trans h.le) (prefix_limit he ht)).trans
    (bounds ⟨t,Nat.lt_succ_iff.mpr ht⟩)

lemma second_exists (G : Game F r) (hn : r+3 ≤ n) (ho : 2 ≤ (outs F).card) :
    ∃ a ∈ F, occ a 3 = 0 ∧ occ a (r+3) < r := by
  by_contra! h
  have sz : (segment n (r+3) \ segment n 3).card = r := by
    rw [card_sdiff_of_subset, segment_count hn, segment_count (by omega : 3 ≤ n)]
    · omega
    · exact fun _ hx => segment_mem.mpr ((segment_mem.mp hx).trans_le (by omega))
  have inc : outs F ⊆ {segment n (r+3) \ segment n 3} := by
    intro b hb
    obtain ⟨hm,he⟩ := mem_filter.mp hb
    have u := G.uniform _ hm
    have eq := le_antisymm (occ_cap b (r+3)) (u.le.trans (h _ hm he))
    have top := (occ_subset b).mp eq
    apply mem_singleton.mpr
    apply eq_of_subset_of_card_le _ (sz.le.trans u.ge)
    intro x hx
    exact mem_sdiff.mpr ⟨top hx,fun e =>
      Nat.not_lt_of_le ((empty_prefix b 3).mp he x hx) (segment_mem.mp e)⟩
  have v := card_le_card inc
  rw [card_singleton] at v
  omega

lemma Game.out1 (G : Game F r) (hn : r+3 ≤ n) (ho : 2 ≤ (outs F).card)
    (V : (frozenCell z).Valid n r 0)
    (bounds : ∀ i : Fin (n+1),
      min (if i.val ≤ r+3 then r-1 else r) (i.val-3) ≤ (frozenCell z).val ∅ i.val) :
    face n z ∈ F := by
  obtain ⟨a,hm,he,lt⟩ := second_exists G hn ho
  have h := G.uniform _ hm
  refine move_earlier G.sh a _ hm (h.trans (V.size ∅).symm) ?_
  intro t ht
  change occ a t ≤ occ ((frozenCell z).points n ∅) t
  rw [V.occ_eq ∅ t ht]
  apply le_trans _ (bounds ⟨t,Nat.lt_succ_iff.mpr ht⟩)
  apply le_min _ (prefix_limit he ht)
  change occ a t ≤ if t ≤ r+3 then r-1 else r
  split
  · next le =>
      have u : cut a t ⊆ cut a (r+3) :=
        fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, ((mem_filter.mp hx).2).trans_le le⟩
      have v : occ a t ≤ occ a (r+3) := card_le_card u
      omega
  · exact (occ_cap a t).trans h.le

end Four
