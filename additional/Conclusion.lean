import Bandas
import PresentResult
import AbsentResult

open Finset Erdos1020Proof
namespace Four.Article
open Four.Next
set_option maxHeartbeats 1500000
set_option Elab.async false
variable {n m : ℕ}

theorem finite29 : Base29 1 :=
  combine_certificates (fun g h => Four.Grid.Present.solve g h) (fun g h t => Four.Grid.Absent.solve g h t)

#print axioms finite29

theorem seven_formula (n : ℕ) :
    Erdos1020.f n 7 4 =
      if n < 28 then n.choose 7 else if n = 28 then (27 : ℕ).choose 7
      else n.choose 7 - (n-3).choose 7 :=
  as_in_FC (seven_target finite29 n)

theorem erdos_1020_7_4 (hn : 27 ≤ n) :
    Erdos1020.f n 7 4 = max (Nat.choose 27 7) (n.choose 7 - (n-4+1).choose 7) :=
  seven_reference (to_ordinary finite29) n hn

theorem seven_literal (n : ℕ) :
    IsGreatest {m : ℕ | ∃ F : Finset (Finset (Fin n)),
        (∀ a ∈ F, a.card = 7) ∧ SevenCheck.overlap F ∧ F.card = m}
      (if n < 28 then n.choose 7 else
        max ((27 : ℕ).choose 7) (n.choose 7 - (n-3).choose 7)) :=
  SevenCheck.seven_sets finite29 n

theorem seven_cases (hn : 29 ≤ n) (F : Finset (Finset (Fin n)))
    (h : ∀ a ∈ F, a.card = 7) (o : SevenCheck.overlap F) :
    F.card = n.choose 7 - (n-3).choose 7 ↔
      ∃ C : Finset (Fin n), C.card = 3 ∧ ∀ a : Finset (Fin n),
        a ∈ F ↔ a.card = 7 ∧ ∃ p ∈ a, p ∈ C :=
  SevenCheck.equality finite29 hn F h o

theorem seven_population (n : ℕ) :
    (ordinaryLayer n 7).card =
      if n < 28 then 1 else if n = 28 then n else n.choose 3 :=
  Four.Next.seven_count finite29 n

theorem seven_nontrivial (hn : 32 ≤ n) :
    IsGreatest {b : ℕ | ∃ F : Finset (Finset (Fin n)),
        (∀ a ∈ F, a.card = 7) ∧ SevenCheck.overlap F ∧ SevenCheck.no_three F ∧
        F.card = b} (n.choose 7 - (n-3).choose 7 + 1 - (n-10).choose 6) :=
  SevenCheck.restricted_bound (restricted_value32 finite29 hn)

theorem seven_restricted (hn : n=28 ∨ 32 ≤ n) : Restricted n 7 :=
  covered_range finite29 hn

theorem seven_classification (hn : 32 ≤ n) (F : Finset (Finset (Fin n))) :
    ((∀ a ∈ F, (a : Finset (Fin n)).card = 7) ∧ ¬F.HasHypergraphMatching 4 ∧
      (∀ C : Finset (Fin n), C.card = 3 → ∃ a ∈ F, Disjoint a C) ∧ F.card = coveredOut n 7) ↔
      ∃ (L : Finset (Fin n)) (c : Fin n) (E : Finset (Fin n)),
        L.card = 2 ∧ c ∉ L ∧ E.card = 7 ∧ Disjoint E (insert c L) ∧
        ∀ a : Finset (Fin n), a ∈ F ↔ a.card = 7 ∧
          (¬Disjoint a L ∨ (c ∈ a ∧ ¬Disjoint a E) ∨ a = E) :=
  seven_covered_equality finite29 hn F

theorem conjecture_three_seven (hn : n=28 ∨ 32 ≤ n) :
    exactlyThree n 7 = fkValue n 7 ∧ exactlyThree n 7 = coveredOut n 7 ∧
    ∀ F : Finset (Finset (Fin n)),
    ((∀ a ∈ F, a.card = 7) ∧ F.HasHypergraphMatching 3 ∧ ¬F.HasHypergraphMatching 4 ∧
      (∀ C : Finset (Fin n), C.card = 3 → ∃ A ∈ F, Disjoint A C) ∧
      F.card = exactlyThree n 7) ↔ Models F 7 :=
  seven_fk finite29 hn

theorem seven_nontrivial_count (hn : 32 ≤ n) :
    (restrictedLayer n 7 (coveredOut n 7)).card =
      n.choose 2 * ((n-2) * (n-3).choose 7) :=
  seven_covered_count finite29 hn

theorem count_seven (hn : 32 ≤ n) (hm : expected n 7 ≤ m) :
    (allAt n 7 m).card = n.choose 3 * (star n 7).choose m +
      if m = expected n 7 then population n 7 else 0 :=
  total32 (to_ordinary finite29) hn hm

theorem numbers32 : Erdos1020.f 32 7 4 = 1805076 ∧ coveredOut 32 7 = 1730464 ∧
    (restrictedLayer 32 7 (coveredOut 32 7)).card = 23224406400 := by
  refine ⟨(seven_formula 32).trans (by decide +kernel), ?_, ?_⟩
  · exact (use_covered (by decide) (restricted_value32 finite29
      (by decide : 32 ≤ (32:ℕ)))).trans (by decide +kernel)
  · exact (seven_nontrivial_count (by decide : 32 ≤ (32:ℕ))).trans (by decide +kernel)

theorem count30 (hm : 1129207 ≤ m) :
    (allAt 30 7 m).card = 4060 * (1147770 : ℕ).choose m :=
  band30 finite29 hm

theorem count31 (hm : 1401820 ≤ m) :
    (allAt 31 7 m).card = 4495 * (1445535 : ℕ).choose m :=
  band31 finite29 hm

#print axioms count30
#print axioms count31
#print axioms numbers32
#print axioms seven_formula
#print axioms erdos_1020_7_4
#print axioms seven_literal
#print axioms seven_cases
#print axioms seven_population
#print axioms seven_nontrivial
#print axioms seven_restricted
#print axioms seven_classification
#print axioms conjecture_three_seven
#print axioms seven_nontrivial_count
#print axioms count_seven
#print axioms Four.Next.through_first
#print axioms Four.Next.extended_count
#print axioms Four.Next.total25
end Four.Article
