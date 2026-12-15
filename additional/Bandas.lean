import BalanceSiete

open Finset Erdos1020Proof
namespace Four.Next
variable {n m d : ℕ} {F : Family n}
set_option maxHeartbeats 1500000
set_option Elab.async false

/-- Keeping the strict one-unit gain at 29 yields an extra layer at each step. -/
theorem margins_strict (v : Base29 1) :
    margin7 30 18564 ∧ margin7 31 43716 ∧ margin7 32 75993 := by
  have a : margin7 29 1 := by
    intro F G two
    rw [show star 29 7 = 902980 by decide +kernel]
    exact v _ G two
  have b := gain_marks (l:=18563) (by decide) a (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c := gain_marks (l:=25152) (by decide) b (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e := gain_marks (l:=32277) (by decide) c (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨b,c,e⟩

theorem gap_from_margin (hn : 29 ≤ n) (h : margin7 n d) (hd : d+1 ≤ (n-10).choose 6)
    (L : Legal F 7) (large : LargeCover F) :
    F.card + d ≤ star n 7 := by
  obtain ⟨G,sz,g,x⟩ := shifted_nontrivial (by omega) (by decide) L large
  by_cases many : 2 ≤ (outs G).card
  · have := h _ g many
    omega
  · have z := Game.outside_cost (k:=6) g (by omega) x
    rw [Nat.sub_sub] at z
    change G.card + (n-10).choose 6 ≤ star n 7 + (outs G).card at z
    omega

theorem count_from_gap (hn : 29 ≤ n) (h : margin7 n d) (hd : d+1 ≤ (n-10).choose 6)
    (hm : star n 7 < m + d) :
    (allAt n 7 m).card = n.choose 3 * (star n 7).choose m := by
  have t := Nat.choose_le_choose 6 (show n-10 ≤ n-4 by omega)
  rw [split_count (r:=7) (by decide) (by omega) (show star n 7 < m + (n-4).choose 6 by omega)]
  have z : restrictedLayer n 7 m = ∅ := by
    apply eq_empty_of_forall_notMem
    intro A a
    obtain ⟨L,Q,sz⟩ := restricted_mem.mp a
    have := gap_from_margin hn h hd L Q
    omega
  rw [z,card_empty,Nat.add_zero]

theorem band30 (v : Base29 1) (hm : 1129207 ≤ m) :
    (allAt 30 7 m).card = 4060 * (1147770 : ℕ).choose m := by
  have b : star 30 7 = 1147770 := by decide +kernel
  rw [count_from_gap (by decide) (margins_strict v).1 (by decide +kernel) (by omega),
    b,show (30 : ℕ).choose 3 = 4060 by decide +kernel]

theorem band31 (v : Base29 1) (hm : 1401820 ≤ m) :
    (allAt 31 7 m).card = 4495 * (1445535 : ℕ).choose m := by
  have b : star 31 7 = 1445535 := by decide +kernel
  rw [count_from_gap (by decide) (margins_strict v).2.1 (by decide +kernel) (by omega),
    b,show (31 : ℕ).choose 3 = 4495 by decide +kernel]

#print axioms margins_strict
#print axioms gap_from_margin
#print axioms count_from_gap
#print axioms band30
#print axioms band31
end Four.Next
