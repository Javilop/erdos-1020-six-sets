import FranjaSiete
import TardiaSiete
import Cierre20
import Cierre23

open Finset Erdos1020Proof
namespace Four.Next
variable {n : ℕ} {H : Family (n+1)}
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem deletion_game6 (G : Game H 6) (room : 26 ≤ n) : Game (part H false) 6 := by
  refine ⟨G.pos,part_shifted G.sh false,?_,part_free G (by omega) false⟩
  intro a ha
  simpa [lifted] using G.uniform _ (mem_part.mp ha)

theorem link_game6 (G : Game H 6) (room : 26 ≤ n) : Game (part H true) 5 := by
  refine ⟨by decide,part_shifted G.sh true,?_,part_free G (by omega) true⟩
  intro a ha
  simpa [lifted] using G.uniform _ (mem_part.mp ha)

/-- If all exteriors must contain the same (r-1)-set, they are few. -/
theorem sparse_full6 {F : Family n} (G : Game F 6) (room : 10 ≤ n)
    (common : ∀ a ∈ outs F, strip n 8 ⊆ a) : (outs F).card ≤ n := by
  let C := strip n 8
  have sz : C.card = 5 := strip_count (by decide) (by omega)
  have sub : outs F ⊆ (univ : Edge n).image (fun x => insert x C) := by
    intro a ha
    have inc : C ⊆ a := common _ ha
    have t : a.card = 6 := G.uniform _ (mem_filter.mp ha).1
    obtain ⟨x,hx⟩ := card_eq_one.mp
      (show (a \ C).card = 1 by rw [card_sdiff_of_subset inc,t,sz])
    exact mem_image.mpr ⟨x,mem_univ _,by rw [← singleton_union,← hx,sdiff_union_of_subset inc]⟩
  exact (card_le_card sub).trans ((card_image_le).trans (by simp))

/-- An exterior which misses a core point forces three distinct
    witnesses for the link. -/
theorem three_in_link6 (G : Game H 6) (room : 26 ≤ n)
    (wide : n < (outs (part H false)).card) :
    (part H true).card + threeLoss (n-10) 3 ≤ star n 5 + (outs (part H true)).card := by
  have aux : ¬ (∀ a ∈ outs (part H false), strip n 8 ⊆ a) :=
    fun h => (Nat.not_le_of_lt wide) (sparse_full6 (deletion_game6 G room) (by omega) h)
  push Not at aux
  obtain ⟨a,ma,miss⟩ := aux
  obtain ⟨i,hi,abs⟩ := not_subset.mp miss
  obtain ⟨low,high⟩ := strip_mem.mp hi
  have bl (j : Fin n) (lo : 7 ≤ j.val) (top : j.val < 10) :
      Blocks (part H true) ((strip n 10).erase j) :=
    G.blocks_link (by omega) (fill_strip (deletion_game6 G room) (by omega) ma abs low (by omega) top)
  let x : Fin n := ⟨7,by omega⟩
  let y : Fin n := ⟨8,by omega⟩
  let z : Fin n := ⟨9,by omega⟩
  have h := triple_holes (t:=n-10) (k:=3) (x:=x) (y:=y) (z:=z)
    (strip_away 10) (by rw [strip_count (by decide) (by omega)]; omega) (by omega)
    (strip_mem.mpr (by unfold x; simp)) (strip_mem.mpr (by unfold y; simp))
    (strip_mem.mpr (by unfold z; simp))
    (by intro e; have := congrArg Fin.val e; simp [x,y] at this)
    (by intro e; have := congrArg Fin.val e; simp [x,z] at this)
    (by intro e; have := congrArg Fin.val e; simp [y,z] at this)
    (bl x (by simp [x]) (by simp [x])) (bl y (by simp [y]) (by simp [y])) (bl z (by simp [z]) (by simp [z]))
  have e := holes_and_outs (part H true) (link_game6 G room).uniform (by omega)
  change threeLoss (n-10) 3 ≤ (meetFamily (segment n 3) 5 \ part H true).card at h
  omega

theorem five_improved : ∀ n ≥ 23, ManyGap n 5 365 := by
  refine many_up (k:=2) (by decide) (by decide) ?_ (fun _ hn => first_4 _ (by omega))
  intro F G two
  have ne : (outs F).Nonempty := card_pos.mp (by omega)
  have h := first_5 23 le_rfl _ G ne
  change F.card + Nat.choose 15 4 ≤ star 23 5 + 1 at h
  rw [show penalty 23 5 = Nat.choose 15 4 + 364 by decide +kernel,
      ← Nat.add_assoc]
  have w := Nat.add_le_add_right h 364
  rwa [Nat.add_assoc (star 23 5) 1 364,show 1+364=365 by rfl] at w

#print axioms five_improved
#print axioms three_in_link6
end Four.Next
