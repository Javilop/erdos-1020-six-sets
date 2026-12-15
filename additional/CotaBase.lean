import SieteTotal

open Finset Erdos1020Proof
namespace Four.Next
variable {n d m : ℕ} {F : Family n}
set_option maxHeartbeats 1500000
set_option Elab.async false

/-- At least two exterior members are required only in this finite test. -/
def Base29 (d : ℕ) : Prop :=
  ∀ A : Family 29, Game A 7 → 2 ≤ (outs A).card → A.card + d ≤ 902980

theorem sustain (v : Base29 d) : ∀ n ≥ 29, ManyGap n 7 (35700-d) := by
  refine many_up (k:=4) (by decide) (by decide) ?_ (fun j hj => loss6 j (by omega))
  intro A g two
  have a := v A g two
  rw [show penalty 29 7 = 35700 by decide +kernel,
      show star 29 7 = 902980 by decide +kernel]
  omega

theorem quantitative_seven (v : Base29 d) (hn : 29 ≤ n)
    (L : Legal F 7) (large : LargeCover F) :
    F.card + (n-10).choose 6 ≤
      star n 7 + max 1 (35700-d-(n-11).choose 5) :=
  general_gap_seven (by omega) L large (sustain v n hn)

theorem gap_at_least (v : Base29 d) (small : d ≤ 27131) (hn : 29 ≤ n)
    (L : Legal F 7) (large : LargeCover F) :
    F.card + d ≤ star n 7 := by
  have t := quantitative_seven v hn L large
  have a := Nat.choose_le_choose 6 (show 19 ≤ n-10 by omega)
  have b := Nat.choose_le_choose 5 (show 18 ≤ n-11 by omega)
  rw [show Nat.choose 19 6 = 27132 by decide +kernel] at a
  rw [show Nat.choose 18 5 = 8568 by decide +kernel] at b
  omega

theorem one_less (v : Base29 d) (pos : 0 < d) : Base29 1 := by
  intro F g h
  have := v F g h
  omega

theorem sharp_bound (v : Base29 1) (hn : 29 ≤ n) : Sharp n 7 (star n 7) := by
  refine ⟨?_,lowerStar (by omega) _⟩
  intro A u f
  by_cases h : LargeCover A
  · have := gap_at_least v (by decide) hn ⟨u,f⟩ h
    omega
  obtain ⟨C,c,g⟩ := (large_iff (by omega)).mp h
  have inc : A ⊆ meetFamily C 7 := fun a ha => meet_mem.mpr ⟨u _ ha,g _ ha⟩
  exact (card_le_card inc).trans_eq (meet_count c)

theorem to_ordinary (v : Base29 1) : Claim 29 7 902980 := by
  have t := (sharp_bound v (n:=29) (by decide)).1
  rwa [show star 29 7 = 902980 by decide +kernel] at t

theorem seven_shapes (v : Base29 1) (hn : 29 ≤ n) (L : Legal F 7) :
    F.card = star n 7 ↔ ∃ C : Edge n, C.card = 3 ∧ F = meetFamily C 7 := by
  constructor
  · intro h
    have hc : ¬LargeCover F := by
      intro t
      have := gap_at_least v (by decide) hn L t
      omega
    obtain ⟨C,c,g⟩ := (large_iff (by omega)).mp hc
    exact ⟨C,c,full_if_covered L.unif c g h⟩
  · rintro ⟨C,c,rfl⟩
    exact meet_count c

theorem lower_threshold (v : Base29 2051) (hn : 34 ≤ n) : Restricted n 7 := by
  refine seven_restricted (by omega) (sustain v n (by omega)) ?_
  exact le_trans (b:=Nat.choose 23 5) (by decide +kernel) (Nat.choose_le_choose _ (by omega))

theorem lower_threshold_two (v : Base29 9366) (hn : 33 ≤ n) : Restricted n 7 := by
  refine seven_restricted (by omega) (sustain v n (by omega)) ?_
  exact le_trans (b:=Nat.choose 22 5) (by decide +kernel) (Nat.choose_le_choose _ (by omega))

#print axioms sustain
#print axioms quantitative_seven
#print axioms gap_at_least
#print axioms sharp_bound
#print axioms to_ordinary
#print axioms seven_shapes
#print axioms lower_threshold
#print axioms lower_threshold_two
end Four.Next
