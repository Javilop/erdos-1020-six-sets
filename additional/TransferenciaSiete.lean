import SieteLibre

open Finset Erdos1020Proof
namespace Four.Next
variable {n d m : ℕ} {F : Family n}
set_option maxHeartbeats 800000

/-- An excess bound at 29 is reduced by the link estimate after we
    forbid a three-point cover. We do not assume equality at 29. -/
theorem improved_seven (h : Claim 29 7 (902980+d)) (hn : 29 ≤ n)
    (L : Legal F 7) (large : LargeCover F) :
    F.card + (n-10).choose 6 ≤ star n 7 + (27132 + d) := by
  have b : Omit 29 7 10 (27132+d) := by
    intro G g _
    have c := h G g.uniform g.free
    change G.card + Nat.choose 19 6 ≤ star 29 7 + (27132+d)
    rw [show Nat.choose 19 6 = 27132 by decide +kernel,
        show star 29 7 = 902980 by decide +kernel]
    omega
  have v : Omit n 7 10 (27132+d) := by
    refine omit_up (k:=5) (l:=29) (by decide) (by decide) (by decide) b ?_ n hn
    intro j hj
    exact omit_raise (k:=4) (m:=9) (loss6 j (by omega)) (by omega)
  obtain ⟨G,sz,g,x⟩ := shifted_nontrivial (by omega) (by decide) L large
  exact (Nat.add_le_add_right sz _).trans (v _ g x)

/-- If d is smaller than the improvement from the link, equality
    requires a unique triple. This is a finite-to-infinite implication. -/
theorem force_seven (h : Claim 29 7 (902980+d)) (hn : 29 ≤ n)
    (cut : 27132+d < (n-10).choose 6) :
    Sharp n 7 (star n 7) ∧
     ∀ F : Family n, Legal F 7 →
      (F.card = star n 7 ↔ ∃ C : Edge n, C.card = 3 ∧ F = meetFamily C 7) := by
  have high {A : Family n} (L : Legal A 7) (sz : star n 7 ≤ A.card) :
      ∃ C : Edge n, C.card = 3 ∧ A = meetFamily C 7 := by
    have hc : ¬LargeCover A := by
      intro t
      have u := improved_seven h hn L t
      omega
    obtain ⟨C,c,g⟩ := (large_iff (by omega)).mp hc
    have inc : A ⊆ meetFamily C 7 := fun a ha => meet_mem.mpr ⟨L.unif _ ha,g _ ha⟩
    exact ⟨C,c,eq_of_subset_of_card_le inc (by rw [meet_count c];exact sz)⟩
  refine ⟨⟨?_,lowerStar (by omega) _⟩,?_⟩
  · intro A u f
    by_contra! h'
    obtain ⟨C,c,rfl⟩ := high ⟨u,f⟩ h'.le
    exact h'.ne (meet_count c).symm
  · intro A L
    constructor
    · exact fun a => high L a.symm.le
    · rintro ⟨C,c,rfl⟩
      exact meet_count c

theorem seven_from_30 (h : Claim 29 7 914607) (hn : 30 ≤ n) :
    Erdos1020.f n 7 4 = star n 7 := by
  have le := Nat.choose_le_choose 6 (show 20 ≤ n-10 by omega)
  rw [show Nat.choose 20 6 = 38760 by decide +kernel] at le
  exact as_in_FC (force_seven (n:=n) (d:=11627) h (by omega) (by omega)).1

theorem seven_from_31 (h : Claim 29 7 930111) (hn : 31 ≤ n) :
    Erdos1020.f n 7 4 = star n 7 := by
  have le := Nat.choose_le_choose 6 (show 21 ≤ n-10 by omega)
  rw [show Nat.choose 21 6 = 54264 by decide +kernel] at le
  exact as_in_FC (force_seven (n:=n) (d:=27131) h (by omega) (by omega)).1

theorem seven_from_32 (h : Claim 29 7 950460) (hn : 32 ≤ n) :
    Erdos1020.f n 7 4 = star n 7 := by
  have le := Nat.choose_le_choose 6 (show 22 ≤ n-10 by omega)
  rw [show Nat.choose 22 6 = 74613 by decide +kernel] at le
  exact as_in_FC (force_seven (n:=n) (d:=47480) h (by omega) (by omega)).1

#print axioms improved_seven
#print axioms force_seven
#print axioms seven_from_30
#print axioms seven_from_31
#print axioms seven_from_32
end Four.Next
