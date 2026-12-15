import DobleBloque
import Subir

open Finset Erdos1020Proof
namespace Four.Next
variable {n t r k : ℕ} {F : Family n}
set_option maxHeartbeats 1300000
set_option Elab.async false

/-- Two exterior members in a shifted family force a pair differing
    in one entry, irrespective of how much the original two intersect. -/
theorem near_pair (G : Game F r) (cap : r + 3 ≤ n) (ho : 2 ≤ (outs F).card) :
    ∃ a b, a ∈ outs F ∧ b ∈ outs F ∧ a ≠ b ∧ (a ∪ b).card = r+1 := by
  obtain ⟨a,ma,ao,lt⟩ := second_exists G cap ho
  have asz := G.uniform a ma
  have sub : ¬ a ⊆ segment n (r+3) :=
    fun s => lt.ne (((occ_subset a).mpr s).trans asz)
  obtain ⟨j,hj,out⟩ := not_subset.mp sub
  have c : segment n 3 ⊆ segment n (r+3) :=
    fun _ h => segment_mem.mpr ((segment_mem.mp h).trans_le (by omega))
  let R := segment n (r+3) \ segment n 3
  have sz : R.card = r := by
    unfold R
    rw [card_sdiff_of_subset c,segment_count cap,segment_count (show 3 ≤ n by omega)]
    omega
  have nex : ¬ R ⊆ a := by
    intro inc
    have eq := eq_of_subset_of_card_le inc (asz.trans sz.symm).le
    exact out ((mem_sdiff.mp (eq.symm ▸ hj : j ∈ R)).1)
  obtain ⟨i,hi,miss⟩ := not_subset.mp nex
  obtain ⟨low,high⟩ := mem_sdiff.mp hi
  have lt0 := segment_mem.mp low
  have large : 3 ≤ i.val := Nat.le_of_not_gt fun h => high (segment_mem.mpr h)
  have ij : i < j := Fin.lt_def.mpr (lt0.trans_le (Nat.le_of_not_gt
    (fun h => out (segment_mem.mpr h))))
  let b := insert i (a.erase j)
  have mb : b ∈ F := G.sh _ _ ij _ ma hj miss
  have bo : occ b 3 = 0 := by
    apply (empty_prefix b 3).mpr
    intro y hy
    rcases mem_insert.mp hy with rfl|u
    · exact large
    · exact (empty_prefix a 3).mp ao y (mem_of_mem_erase u)
  have ne : a ≠ b := fun he => miss (he.symm ▸ (mem_insert_self _ _ : i ∈ b))
  have eq : a ∪ b = insert i a := by
    ext x
    simp only [b,mem_union,mem_insert,mem_erase]
    tauto
  exact ⟨a,b,mem_filter.mpr ⟨ma,ao⟩,mem_filter.mpr ⟨mb,bo⟩,ne,
    by rw [eq,card_insert_of_notMem miss,asz]⟩

lemma deletion_pair {H : Family (n+1)} (G : Game H (k+1)) (room : k+5 ≤ n)
    (many : 2 ≤ (outs H).card) : 2 ≤ (outs (part H false)).card := by
  by_cases ne : (outs (part H true)).Nonempty
  · obtain ⟨a,ha⟩ := ne
    obtain ⟨ma,ao⟩ := mem_filter.mp ha
    have sz : a.card = k := by simpa [lifted] using G.uniform _ (mem_part.mp ma)
    let T := (univ : Edge n) \ (a ∪ segment n 3)
    have big : 1 < T.card := by
      unfold T
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
        card_union_of_disjoint (outside_avoids _ ao),sz,segment_count (by omega : 3 ≤ n)]
      omega
    have make (i) (hi : i ∈ T) : insert i a ∈ outs (part H false) := by
      have mi : i ∉ a := fun e => (mem_sdiff.mp hi).2 (mem_union_left _ e)
      have vi : 3 ≤ i.val := Nat.le_of_not_gt fun h =>
        (mem_sdiff.mp hi).2 (mem_union_right _ (segment_mem.mpr h))
      refine mem_filter.mpr ⟨mem_part.mpr ?_,(empty_prefix _ _).mpr ?_⟩
      · have u := G.sh _ _ (Fin.castSucc_lt_last i) _ (mem_part.mp ma)
          (by simp [lifted]) (fun h => mi (lower_in.mp h))
        have no : Fin.last n ∉ a.map Fin.castSuccEmb := by
          intro h
          obtain ⟨y,_,he⟩ := mem_map.mp h
          exact (Fin.castSucc_lt_last y).ne he
        simpa [lifted,no] using u
      · intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact vi
        · exact (empty_prefix a 3).mp ao x hx
    obtain ⟨i,hi,j,hj,diff⟩ := one_lt_card.mp big
    apply one_lt_card.mpr
    refine ⟨_,make i hi,_,make j hj,?_⟩
    intro h
    have s : i ∈ insert j a := h ▸ (mem_insert_self i a)
    exact (mem_sdiff.mp hi).2 (mem_union_left _ ((mem_insert.mp s).resolve_left diff))
  · have u := split_card (outs H)
    rw [← outs_part H false (by omega),← outs_part H true (by omega),
      not_nonempty_iff_eq_empty.mp ne,card_empty] at u
    omega

theorem link_paired {H : Family (n+1)} (G : Game H (k+3)) (cap : 4*(k+3) ≤ n)
    (many : 2 ≤ (outs (part H false)).card) (no : ¬ (outs (part H true)).Nonempty) :
    (part H true).card + twoLoss (n-(k+7)) k ≤ star n (k+2) := by
  have gd : Game (part H false) (k+3) := by
    refine ⟨G.pos,part_shifted G.sh false,?_,part_free G (by omega) false⟩
    intro a ha
    simpa [lifted] using G.uniform _ (mem_part.mp ha)
  obtain ⟨A,B,a,b,ne,sz⟩ := near_pair gd (by omega) many
  obtain ⟨am,ao⟩ := mem_filter.mp a
  obtain ⟨bm,bo⟩ := mem_filter.mp b
  have h := double_holes (t:=n-(k+7)) (k:=k) (outside_avoids _ ao) (outside_avoids _ bo)
    ((gd.uniform _ am).trans (gd.uniform _ bm).symm) ne (by omega) (by omega)
    (G.blocks_link (by omega) am) (G.blocks_link (by omega) bm)
  have u : ∀ a ∈ part H true, a.card = k+2 := by
    intro a ha
    simpa [lifted] using G.uniform _ (mem_part.mp ha)
  have sub := not_nonempty_iff_eq_empty.mp no
  rw [outs_eq u] at sub
  have le := card_le_card (sdiff_eq_empty_iff_subset.mp sub)
  change twoLoss (n-(k+7)) k ≤ (meetFamily (segment n 3) (k+2) \ part H true).card at h
  rw [card_sdiff_of_subset (sdiff_eq_empty_iff_subset.mp sub),
    meet_count (segment_count (by omega : 3 ≤ n))] at h
  rw [meet_count (segment_count (by omega : 3 ≤ n))] at le
  omega

#print axioms near_pair
#print axioms deletion_pair
#print axioms link_paired
end Four.Next
