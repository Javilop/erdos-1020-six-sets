import CotaBase

open Finset Erdos1020Proof
namespace Four.Next
variable {n r k z l : ℕ} {F : Family n}
set_option maxHeartbeats 1500000
set_option Elab.async false

/-- Absence of the first exterior set ending at l leaves all exterior
    members on the points 3 through l-1. -/
theorem late_core (G : Game F r) (cap : 3 ≤ l) (hn : l ≤ n)
    (V : (frozenCell z).Valid n r 0)
    (bounds : ∀ i : Fin (n+1),
        min (if i.val ≤ l then r-1 else r) (i.val-3) ≤ (frozenCell z).val ∅ i.val)
    (hz : face n z ∉ F) :
    (outs F).card ≤ (l-3).choose r := by
  let S := segment n l \ segment n 3
  have sz : S.card = l-3 := by
    unfold S
    rw [card_sdiff_of_subset,segment_count hn,segment_count (by omega : 3 ≤ n)]
    exact fun _ hx => segment_mem.mpr ((segment_mem.mp hx).trans_le cap)
  suffices inc : outs F ⊆ S.powersetCard r by
    have := card_le_card inc
    rwa [card_powersetCard,sz] at this
  intro a ha
  obtain ⟨hm,he⟩ := mem_filter.mp ha
  have h := G.uniform a hm
  have sub : a ⊆ segment n l := by
    by_contra nf
    have less : occ a l < r := by
      have := occ_cap a l
      have u := mt (occ_subset a).mp nf
      omega
    apply hz
    refine move_earlier G.sh a _ hm (h.trans (V.size ∅).symm) ?_
    intro t ht
    change occ a t ≤ occ ((frozenCell z).points n ∅) t
    rw [V.occ_eq ∅ t ht]
    apply le_trans _ (bounds ⟨t,Nat.lt_succ_iff.mpr ht⟩)
    apply le_min _ (prefix_limit he ht)
    change occ a t ≤ if t ≤ l then r-1 else r
    split
    · next le =>
        have u : cut a t ⊆ cut a l :=
          fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, ((mem_filter.mp hx).2).trans_le le⟩
        have v : occ a t ≤ occ a l := card_le_card u
        omega
    · exact (occ_cap a t).trans h.le
  exact mem_powersetCard.mpr ⟨fun x hx =>
    mem_sdiff.mpr ⟨sub hx,disjoint_left.mp (outside_avoids _ he) hx⟩,h⟩

/-- The extra holes can be charged directly in the original family. -/
theorem many_own (G : Game F (k+2)) (cap : 4*(k+2)+1 ≤ n)
    (two : 2 ≤ (outs F).card) :
    F.card + twoLoss (n-(k+6)) k ≤ star n (k+2) + (outs F).card := by
  obtain ⟨A,B,a,b,ne,sz⟩ := near_pair G (by omega) two
  obtain ⟨am,ao⟩ := mem_filter.mp a
  obtain ⟨bm,bo⟩ := mem_filter.mp b
  have h := double_holes (t:=n-(k+6)) (k:=k) (outside_avoids _ ao) (outside_avoids _ bo)
    ((G.uniform _ am).trans (G.uniform _ bm).symm) ne (by omega) (by omega)
    (G.blocks am) (G.blocks bm)
  have := holes_and_outs F G.uniform (by omega)
  omega

def first19 := 170277282318432095372820000041555951981218506779918336

theorem absent19 {A : Family 30} (g : Game A 7) (h : 2 ≤ (outs A).card)
    (no : face 30 first19 ∉ A) : A.card ≤ 1108822 := by
  have n := late_core (l:=19) g (by decide) (by decide) (by rfl) (by decide +kernel) no
  have q := many_own (k:=5) g (by decide) h
  rw [show twoLoss (30-(5+6)) 5 = 50388 by decide +kernel,
      show star 30 7 = 1147770 by decide +kernel] at q
  rw [show Nat.choose (19-3) 7 = 11440 by decide +kernel] at n
  omega

theorem rank_seven_reduction
    (yes : ∀ A : Family 30, Game A 7 → face 30 first19 ∈ A → A.card ≤ 1109010) :
    ∀ n ≥ 30, Restricted n 7 := by
  have init : ManyGap 30 7 11628 := by
    intro A G h
    rw [show penalty 30 7 = 50388 by decide +kernel,
        show star 30 7 = 1147770 by decide +kernel]
    by_cases t : face 30 first19 ∈ A
    · have := yes A G t
      omega
    · have := absent19 G h t
      omega
  intro n hn
  have all := many_up (k:=4) (by decide) (by decide) init (fun j hj => loss6 j (by omega)) n hn
  refine seven_restricted hn all ?_
  exact le_trans (b:=Nat.choose 19 5) (by decide +kernel) (Nat.choose_le_choose _ (by omega))

#print axioms late_core
#print axioms many_own
#print axioms absent19
#print axioms rank_seven_reduction
end Four.Next
