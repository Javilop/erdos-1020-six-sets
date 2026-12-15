import EscalonSiete
import Cierre26
import Todas

open Finset Erdos1020Proof
namespace Four.Next
variable {n d m : ℕ} {F : Family n}
set_option maxHeartbeats 0

/-- A stronger alternative to the deletion/link estimate. The last-point
    link has rank six, where the covering problem has already been solved. -/
theorem exterior_seven (hn : 28 ≤ n) : Omit n 7 10 203254 := by
  refine omit_up (k:=5) (l:=28) (by decide) (by decide) (by decide) ?_ ?_ n hn
  · intro F G _
    have a := (kleitman (n:=28) (r:=7) (by decide) (by decide)).1 F G.uniform G.free
    exact (Nat.add_le_add_right a _).trans (by decide +kernel)
  · intro j hj
    exact omit_raise (k:=4) (m:=9) (loss6 j (by omega)) (by omega)

/-- Applies to arbitrary labels, with no compression assumption. -/
theorem seven_gap (hn : 28 ≤ n) (L : Legal F 7) (h : LargeCover F) :
    F.card + (n-10).choose 6 ≤ star n 7 + 203254 := by
  obtain ⟨G,sz,g,x⟩ := shifted_nontrivial (by omega) (by decide) L h
  exact (Nat.add_le_add_right sz _).trans (exterior_seven hn _ g x)

/-- If not covered by a triple, the family misses at least 26,976 places
    even at the first ground size in this range. -/
theorem seven_far (hn : 36 ≤ n) (L : Legal F 7) (h : LargeCover F) :
    F.card + 26976 ≤ star n 7 := by
  have a := seven_gap (by omega) L h
  have b := Nat.choose_le_choose 6 (show 26 ≤ n-10 by omega)
  rw [show Nat.choose 26 6 = 230230 by decide +kernel] at b
  omega

theorem seven_max (hn : 36 ≤ n) : Sharp n 7 (star n 7) := by
  refine ⟨?_,lowerStar (by omega) _⟩
  intro F u f
  by_cases h : LargeCover F
  · have t := seven_far hn ⟨u,f⟩ h
    omega
  obtain ⟨C,c,g⟩ := (large_iff (by omega)).mp h
  have inc : F ⊆ meetFamily C 7 := fun a ha => meet_mem.mpr ⟨u _ ha,g _ ha⟩
  exact (card_le_card inc).trans_eq (meet_count c)

theorem seven_free (hn : 36 ≤ n) :
    Erdos1020.f n 7 4 = n.choose 7 - (n-3).choose 7 :=
  as_in_FC (seven_max hn)

theorem seven_extremizers (hn : 36 ≤ n) (L : Legal F 7) :
    F.card = star n 7 ↔ ∃ C : Edge n, C.card = 3 ∧ F = meetFamily C 7 := by
  constructor
  · intro h
    have hc : ¬LargeCover F := by
      intro t
      have u := seven_far hn L t
      omega
    obtain ⟨C,c,g⟩ := (large_iff (by omega)).mp hc
    exact ⟨C,c,full_if_covered L.unif c g h⟩
  · rintro ⟨C,c,rfl⟩
    exact meet_count c

theorem seven_high_layers (hn : 28 ≤ n)
    (cut : star n 7 + 203254 < m + (n-10).choose 6) :
    (allAt n 7 m).card = n.choose 3 * (star n 7).choose m := by
  have le := Nat.choose_le_choose 6 (show n-10 ≤ n-4 by omega)
  have th : star n 7 < m + (n-4).choose (7-1) := by
    change star n 7 < m + (n-4).choose 6
    omega
  have em : restrictedLayer n 7 m = ∅ := by
    apply eq_empty_of_forall_notMem
    intro H h
    obtain ⟨L,Q,sz⟩ := restricted_mem.mp h
    have t := seven_gap hn L Q
    omega
  rw [split_count (by decide) (by omega) th,em,card_empty,add_zero]

#print axioms exterior_seven
#print axioms seven_gap
#print axioms seven_far
#print axioms seven_max
#print axioms seven_free
#print axioms seven_extremizers
#print axioms seven_high_layers
end Four.Next
