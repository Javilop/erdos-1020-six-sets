import Tamiz

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



open Packed
variable {F : Family n} {m i h z : ℕ} {a : State}

theorem Bounded.under (ha : Bounded F r m a) (G : Game F r) (hr : r ≤ 7)
    (miss : face n z ∉ F) (V : (frozenCell z).Valid n r m)
    (test : turboOrder n (a.t.get i) (frozenCell z) = true) :
    Bounded F r m (cancel a i h) := by
  constructor
  · simpa only [cancel,Sheet.valid_put] using ha.valid
  have cmp := orderSound hr (Sheet.get_valid ha.valid i) V test
  have v := G.by_order (Sheet.get_valid ha.valid i) V cmp
  have h1 : score F (frozenCell z) = 0 := by simp [frozenCell,exactBit,bit,miss]
  rw [h1] at v
  have e := Nat.eq_zero_of_le_zero v
  simpa only [cancel,Sheet.value_put,e, Nat.cast_zero,mul_zero,add_zero] using ha.upper

lemma Game.excludes_face (G : Game F r) {w : ℕ}
    (miss : face n z ∉ F) (V : (frozenCell z).Valid n r 0)
    (W : (frozenCell w).Valid n r 0)
    (test : compareBox n (frozenCell w) (frozenCell z) = true) :
    face n w ∉ F := by
  intro mem
  have p := G.by_order W V test
  simp [frozenCell,exactBit,bit,mem,miss] at p

lemma Game.support (G : Game F r)
    (mem : face n z ∈ F) (V : (frozenCell z).Valid n r 0)
    (test : ∀ i : Fin (n+1), min i.val (if i.val ≤ m then r-1 else r) +
      3 * (frozenCell z).val ∅ i.val ≤ i.val) :
    F ⊆ (segment n m).powersetCard r := by
  intro A h
  have u := G.uniform _ h
  apply mem_powersetCard.mpr
  refine ⟨?_,u⟩
  rw [← occ_subset]
  apply le_antisymm (occ_cap A m)
  by_contra! less
  apply G.no4 h mem mem mem
  intro t ht
  have H := test ⟨t,Nat.lt_succ_iff.mpr ht⟩
  have hc : occ (face n z) t = (frozenCell z).val ∅ t := V.occ_eq ∅ t ht
  rw [hc]
  have low : occ A t ≤ min t (if t≤m then r-1 else r) := by
    refine le_min (occ_bound _ ht) ?_
    split
    · next le =>
        have sub : cut A t ⊆ cut A m := fun _ h =>
          mem_filter.mpr ⟨(mem_filter.mp h).1, ((mem_filter.mp h).2).trans_le le⟩
        have occ_le : occ A t ≤ occ A m := card_le_card sub
        omega
    · exact (occ_cap A t).trans u.le
  change min t (if t≤m then r-1 else r) + 3*(frozenCell z).val ∅ t ≤ t at H
  omega

#print axioms Bounded.under
#print axioms Game.support
end Four
