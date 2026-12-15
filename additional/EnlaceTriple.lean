import FranjaSiete
import TardiaSiete

open Finset Erdos1020Proof
namespace Four.Next
variable {n : ℕ} {H : Family (n+1)}
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem deletion_game (G : Game H 7) (room : 29 ≤ n) : Game (part H false) 7 := by
  refine ⟨G.pos,part_shifted G.sh false,?_,part_free G (by omega) false⟩
  intro a ha
  simpa [lifted] using G.uniform _ (mem_part.mp ha)

theorem link_game (G : Game H 7) (room : 29 ≤ n) : Game (part H true) 6 := by
  refine ⟨by decide,part_shifted G.sh true,?_,part_free G (by omega) true⟩
  intro a ha
  simpa [lifted] using G.uniform _ (mem_part.mp ha)

/-- Either an exterior in the deletion misses a point of the core or
    the link has at most one exterior. -/
theorem sparse_link (G : Game H 7) (room : 29 ≤ n)
    (common : ∀ a ∈ outs (part H false), strip n 9 ⊆ a) :
    (outs H).card ≤ n+1 := by
  have bound := sparse_full (deletion_game G room) (by omega) common
  have u := split_card (outs H)
  rw [← outs_part H false (by omega),← outs_part H true (by omega)] at u
  suffices inc : outs (part H true) ⊆ {strip n 9} by
    have := card_le_card inc
    rw [card_singleton] at this
    omega
  intro a ha
  obtain ⟨ma,ao⟩ := mem_filter.mp ha
  have sz := (link_game G room).uniform _ ma
  let T := (univ : Edge n) \ (a ∪ segment n 9)
  have big : 0 < T.card := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have := card_union_le a (segment n 9)
    rw [segment_count (by omega : 9 ≤ n)] at this
    omega
  obtain ⟨i,hi⟩ := card_pos.mp big
  have mi : i ∉ a := fun e => (mem_sdiff.mp hi).2 (mem_union_left _ e)
  have vi : 9 ≤ i.val := Nat.le_of_not_gt fun h =>
    (mem_sdiff.mp hi).2 (mem_union_right _ (segment_mem.mpr h))
  have mem : insert i a ∈ outs (part H false) := by
    refine mem_filter.mpr ⟨mem_part.mpr ?_,(empty_prefix _ _).mpr ?_⟩
    · have h := G.sh _ _ (Fin.castSucc_lt_last i) _ (mem_part.mp ma)
        (by simp [lifted]) (fun h => mi (lower_in.mp h))
      simpa [lifted] using h
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · omega
      · exact (empty_prefix a 3).mp ao x hx
  have sub : strip n 9 ⊆ a := by
    intro x hx
    refine (mem_insert.mp (common _ mem hx)).resolve_left ?_
    intro e
    subst x
    exact (Nat.not_lt_of_le vi) (strip_mem.mp hx).2
  exact mem_singleton.mpr (eq_of_subset_of_card_le sub (by
    rw [strip_count (by decide) (by omega),sz])).symm

/-- An exterior which misses a core point forces three distinct
    witnesses for the link. -/
theorem three_in_link (G : Game H 7) (room : 29 ≤ n)
    (wide : n+1 < (outs H).card) :
    (part H true).card + threeLoss (n-11) 4 ≤ star n 6 + (outs (part H true)).card := by
  have aux : ¬ (∀ a ∈ outs (part H false), strip n 9 ⊆ a) :=
    fun h => (Nat.not_le_of_lt wide) (sparse_link G room h)
  push Not at aux
  obtain ⟨a,ma,miss⟩ := aux
  obtain ⟨i,hi,abs⟩ := not_subset.mp miss
  obtain ⟨low,high⟩ := strip_mem.mp hi
  have bl (j : Fin n) (lo : 8 ≤ j.val) (top : j.val < 11) :
      Blocks (part H true) ((strip n 11).erase j) :=
    G.blocks_link (by omega) (fill_strip (deletion_game G room) (by omega) ma abs low (by omega) top)
  let x : Fin n := ⟨8,by omega⟩
  let y : Fin n := ⟨9,by omega⟩
  let z : Fin n := ⟨10,by omega⟩
  have h := triple_holes (t:=n-11) (k:=4) (x:=x) (y:=y) (z:=z)
    (strip_away 11) (by rw [strip_count (by decide) (by omega)]; omega) (by omega)
    (strip_mem.mpr (by unfold x; simp)) (strip_mem.mpr (by unfold y; simp))
    (strip_mem.mpr (by unfold z; simp))
    (by intro e; have := congrArg Fin.val e; simp [x,y] at this)
    (by intro e; have := congrArg Fin.val e; simp [x,z] at this)
    (by intro e; have := congrArg Fin.val e; simp [y,z] at this)
    (bl x (by simp [x]) (by simp [x])) (bl y (by simp [y]) (by simp [y])) (bl z (by simp [z]) (by simp [z]))
  have e := holes_and_outs (part H true) (link_game G room).uniform (by omega)
  change threeLoss (n-11) 4 ≤ (meetFamily (segment n 3) 6 \ part H true).card at h
  omega

#print axioms sparse_link
#print axioms three_in_link
end Four.Next
