import Lectura
import Tabla5

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



/-- The equality question at the end of Section 7 of H. C. Jung's
    *One point past the partition* (DOI 10.5281/zenodo.25082789).
    Here r=5, four disjoint edges are forbidden and every triple
    misses at least one member. All families may be labelled arbitrarily. -/
theorem five_question (hn : 22 ≤ n) (F : Finset (Finset (Fin n))) :
    ((∀ a ∈ F, (a : Finset (Fin n)).card = 5) ∧ ¬F.HasHypergraphMatching 4 ∧
      (∀ C : Finset (Fin n), C.card = 3 → ∃ a ∈ F, Disjoint a C) ∧ F.card = coveredOut n 5) ↔
    if n = 22 then
      ∃ S : Finset (Fin n), S.card = 7 ∧
        ∀ a : Finset (Fin n), a ∈ F ↔ a.card = 5 ∧ 2 ≤ (a ∩ S).card
    else
      ∃ (L : Finset (Fin n)) (c : Fin n) (E : Finset (Fin n)),
        L.card = 2 ∧ c ∉ L ∧ E.card = 5 ∧ Disjoint E (insert c L) ∧
        ∀ a : Finset (Fin n), a ∈ F ↔ a.card = 5 ∧
          (¬Disjoint a L ∨ (c ∈ a ∧ ¬Disjoint a E) ∨ a = E) := by
  have v := restricted5 n (by omega)
  rw [use_covered (by omega) v.1]
  have z : ((∀ a ∈ F, a.card = 5) ∧ ¬F.HasHypergraphMatching 4 ∧
      (∀ C : Finset (Fin n), C.card = 3 → ∃ a ∈ F, Disjoint a C) ∧ F.card = expected n 5) ↔
      Models F 5 := by
    rw [← v.2 F]
    exact ⟨fun t => ⟨⟨t.1,t.2.1⟩,(misses_iff (by omega) F).mp t.2.2.1,t.2.2.2⟩,
      fun t => ⟨t.1.unif,t.1.free,(misses_iff (by omega) F).mpr t.2.1,t.2.2⟩⟩
  rw [z,Models,if_neg (by omega : ¬ n ≤ 4*5+1)]
  by_cases q : n = 22
  · rw [if_pos q,if_pos (show (5=3 ∧ n≤15) ∨ (5=4 ∧ n≤19) ∨ (5=5 ∧ n≤22) by omega)]
    rfl
  · rw [if_neg q,if_neg (show ¬((5=3 ∧ n≤15) ∨ (5=4 ∧ n≤19) ∨ (5=5 ∧ n≤22)) by omega)]
    exact raw_mixed (by decide)

theorem five_value (hn : 22 ≤ n) :
    coveredOut n 5 =
      if n = 22 then 13776 else n.choose 5 - (n-3).choose 5 + 1 - (n-8).choose 4 := by
  rw [use_covered (by omega) (restricted5 n (by omega)).1,expected,if_neg (by omega : ¬ n ≤ 4*5+1)]
  by_cases q : n = 22
  · subst n
    decide +kernel
  · rw [if_neg q,if_neg (show ¬((5=3 ∧ n≤15) ∨ (5=4 ∧ n≤19) ∨ (5=5 ∧ n≤22)) by omega)]
    rfl

#print axioms five_question
#print axioms five_value

end Four
