import CapaInicial
import Huecos
import HuecosSiete

open Finset Erdos1020Proof
namespace Four.Next.Window
variable {n : ℕ} {H : Family (n+1)}
set_option maxHeartbeats 1500000
set_option Elab.async false

/-- The deletion contains the seed. Hence its thirty-five shifts
    block the link, contributing all five tiers of holes. -/
theorem six_holes (G : Game H 7) (g : Game (part H false) 7)
    (l : Game (part H true) 6) (hn : n = 29 ∨ n = 30)
    (v : seed n 7 ∈ part H false) :
    (part H true).card + need (n-14) ≤ star n 6 + (outs (part H true)).card := by
  have v0 : occ (seed n 7) 3 = 0 := by rcases hn with rfl|rfl <;> decide +kernel
  have v1 : occ (seed n 7) 11 ≤ 4 := by rcases hn with rfl|rfl <;> decide +kernel
  have bl (R : Edge n) (p : R ∈ (marks n 7).powersetCard 4) :
      Blocks (part H true) (strip n 14 \ R) :=
    G.blocks_link (by omega) (force_layer g (by omega) (by decide)
      (mem_filter.mpr ⟨v,v0⟩) v1 p)
  have size : (marks n 7).card = 7 := by rcases hn with rfl|rfl <;> decide +kernel
  have h := seven_marked_holes (t:=n-14) (strip_away 14)
    (by rw [strip_count (by decide) (by omega)]; omega)
    (by omega) size sdiff_subset bl
  have e := holes_and_outs (part H true) l.uniform (by omega)
  omega

/-- A rank-six exterior missing one of the first five available points
    produces three blocking sets for the rank-five link. -/
theorem five_holes (G : Game H 6) (g : Game (part H false) 6)
    (l : Game (part H true) 5) (room : 26 ≤ n) {a : Edge n}
    (ma : a ∈ outs (part H false)) (miss : ¬strip n 8 ⊆ a) :
    (part H true).card + threeLoss (n-10) 3 ≤ star n 5 + (outs (part H true)).card := by
  obtain ⟨i,hi,abs⟩ := not_subset.mp miss
  obtain ⟨low,high⟩ := strip_mem.mp hi
  have bl (j : Fin n) (lo : 7 ≤ j.val) (top : j.val < 10) :
      Blocks (part H true) ((strip n 10).erase j) :=
    G.blocks_link (by omega) (fill_strip g (by omega) ma abs low (by omega) top)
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
  have e := holes_and_outs (part H true) l.uniform (by omega)
  change threeLoss (n-10) 3 ≤ (meetFamily (segment n 3) 5 \ part H true).card at h
  omega

theorem seed_restrict {r : ℕ} (hr : r = 6 ∨ r = 7) (hn : n = 29 ∨ n = 30)
    (h : seed (n+1) r ∈ H) : seed n r ∈ part H false := by
  apply mem_part.mpr
  rw [show lifted false (seed n r) = seed (n+1) r by
    rcases hr with rfl|rfl <;> rcases hn with rfl|rfl <;> decide +kernel]
  exact h

theorem five_covered {L : Family 30} (G : Game L 6) (g : Game (part L false) 6)
    (l : Game (part L true) 5) (u : seed 29 6 ∈ part L false)
    (zero : (outs (part L true)).card = 0) :
    (part L true).card + 5984 ≤ star 29 5 := by
  have opt : occ (seed 29 6) 3 = 0 := by decide +kernel
  have miss : ¬ strip 29 8 ⊆ seed 29 6 := by decide +kernel
  have c := five_holes G g l (by decide) (mem_filter.mpr ⟨u,opt⟩) miss
  rw [show threeLoss (29-10) 3 = 6783 by decide +kernel] at c
  omega

#print axioms six_holes
#print axioms five_holes
#print axioms seed_restrict
#print axioms five_covered
end Four.Next.Window
