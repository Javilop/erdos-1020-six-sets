import Resultado31
import Conclusion
import LinkHighResult
import LinkLowResult

open Finset Erdos1020Proof
namespace Four.Article
open Four.Next
set_option maxHeartbeats 1500000
set_option Elab.async false
variable {n m : ℕ}

theorem finiteLink : Window.LinkClaim :=
  Window.join (fun _ g h => Four.Projected.LinkHigh.solve g h)
    (fun _ g h t => Four.Projected.LinkLow.solve g h t)

theorem exact31 : Restricted 31 7 :=
  Window.from_links (to_ordinary finite29) finiteLink

theorem boundary31 :
    coveredOut 31 7 = 1391272 ∧
    (restrictedLayer 31 7 (coveredOut 31 7)).card = 15966779400 :=
  Window.numbers finite29 finiteLink

theorem labelled31 (hm : 1391272 ≤ m) :
    (allAt 31 7 m).card = 4495 * (1445535 : ℕ).choose m +
    if m = 1391272 then 15966779400 else 0 :=
  Window.labelled finite29 finiteLink hm

theorem value_from31 (hn : 31 ≤ n) :
    IsGreatest {b : ℕ | ∃ F : Finset (Finset (Fin n)),
        (∀ a ∈ F, a.card = 7) ∧ SevenCheck.overlap F ∧ SevenCheck.no_three F ∧
        F.card = b} (n.choose 7 - (n-3).choose 7 + 1 - (n-10).choose 6) :=
  SevenCheck.restricted_bound (Window.value finite29 finiteLink hn)

theorem classify_from31 (hn : 31 ≤ n) (F : Finset (Finset (Fin n))) :
    ((∀ a ∈ F, (a : Finset (Fin n)).card = 7) ∧ ¬F.HasHypergraphMatching 4 ∧
      (∀ C : Finset (Fin n), C.card = 3 → ∃ a ∈ F, Disjoint a C) ∧ F.card = coveredOut n 7) ↔
      ∃ (L : Finset (Fin n)) (c : Fin n) (E : Finset (Fin n)),
        L.card = 2 ∧ c ∉ L ∧ E.card = 7 ∧ Disjoint E (insert c L) ∧
        ∀ a : Finset (Fin n), a ∈ F ↔ a.card = 7 ∧
          (¬Disjoint a L ∨ (c ∈ a ∧ ¬Disjoint a E) ∨ a = E) :=
  Window.classification finite29 finiteLink hn F

theorem three_from31 (hn : n=28 ∨ 31 ≤ n) :
    exactlyThree n 7 = fkValue n 7 ∧ exactlyThree n 7 = coveredOut n 7 ∧
    ∀ F : Finset (Finset (Fin n)),
    ((∀ a ∈ F, a.card = 7) ∧ F.HasHypergraphMatching 3 ∧ ¬F.HasHypergraphMatching 4 ∧
      (∀ C : Finset (Fin n), C.card = 3 → ∃ A ∈ F, Disjoint A C) ∧
      F.card = exactlyThree n 7) ↔ Models F 7 :=
  Window.matching_three finite29 finiteLink hn

theorem nontrivial_count_from31 (hn : 31 ≤ n) :
    (restrictedLayer n 7 (coveredOut n 7)).card =
      n.choose 2 * ((n-2) * (n-3).choose 7) :=
  Window.number finite29 finiteLink hn

theorem count_from31 (hn : 31 ≤ n) (hm : expected n 7 ≤ m) :
    (allAt n 7 m).card = n.choose 3 * (star n 7).choose m +
      if m = expected n 7 then population n 7 else 0 :=
  Window.count finite29 finiteLink hn hm

open Four.Next.Window

/-- The deletion containing the witness is already one below the ordinary maximum.
This extends the exact enumeration by 5,577 sizes on thirty points. -/
theorem improved_margin30 :
    margin7 30 24141 := by
  intro F G two
  by_cases small : (outs F).card ≤ 12936
  · have c := many_own (k:=5) G (by decide) two
    rw [show twoLoss (30-(5+6)) 5 = 50388 by decide +kernel,
      show 5+2=7 by rfl] at c
    omega
  have p := plenty G (by decide) (by decide) (by
    rw [show 56 * Nat.choose (30-8) (7-5) = 12936 by decide +kernel]
    omega)
  have v := seed_restrict (Or.inr rfl) (Or.inl rfl) p
  have g := deletion_game G (by decide)
  have l := link_game G (by decide)
  have b : (part F false).card + 1 ≤ star 29 7 := by
    by_cases large : 2 ≤ (outs (part F false)).card
    · rw [show star 29 7 = 902980 by decide +kernel]
      exact finite29 _ g large
    have non : (outs (part F false)).Nonempty :=
      ⟨seed 29 7, mem_filter.mpr ⟨v, by decide +kernel⟩⟩
    have t := Game.outside_cost (k:=6) g (by decide) non
    rw [show Nat.choose (29 - (6+1) - 3) 6 = 27132 by decide +kernel,
      show 6+1=7 by rfl] at t
    omega
  have c : (part F true).card + 24140 ≤ star 29 6 := by
    by_cases large : 1176 < (outs (part F true)).card
    · exact six_tail finiteLink l (plenty l (by decide) (by decide) (by
        rw [show 56 * Nat.choose (29-8) (6-5) = 1176 by decide +kernel]
        exact large))
    have z := six_holes G g l (Or.inl rfl) v
    rw [show need (29-14) = 26313 by decide +kernel] at z
    omega
  have s := split_card F
  have w : star 30 7 = star 29 7 + star 29 6 := star_pascal (r:=6) (n:=29) (by decide)
  omega

theorem restricted_upper30
    {F : Family 30} (L : Legal F 7) (large : LargeCover F) :
    F.card ≤ 1123629 := by
  have a := gap_from_margin (by decide) improved_margin30
    (by decide +kernel) L large
  rw [show star 30 7 = 1147770 by decide +kernel] at a
  omega

theorem labelled30 (hm : 1123630 ≤ m) :
    (allAt 30 7 m).card = 4060 * (1147770 : ℕ).choose m := by
  have b : star 30 7 = 1147770 := by decide +kernel
  rw [count_from_gap (by decide) improved_margin30
    (by decide +kernel) (by omega), b,show (30 : ℕ).choose 3 = 4060 by decide +kernel]

#print axioms improved_margin30
#print axioms restricted_upper30
#print axioms labelled30
#print axioms finiteLink
#print axioms exact31
#print axioms boundary31
#print axioms labelled31
#print axioms value_from31
#print axioms classify_from31
#print axioms three_from31
#print axioms nontrivial_count_from31
#print axioms count_from31

end Four.Article
