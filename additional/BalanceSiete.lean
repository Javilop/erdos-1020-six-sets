import Avance32
import Cambio25
import Lectura
import Cuentas
import Saturadas

open Finset Erdos1020Proof
namespace Four.Next
variable {n : ℕ}
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem seven_boundary : Restricted 28 7 :=
  restricted_of (by decide) (by decide) (border_nontrivial (by decide) rfl)
    (border_types (by decide) rfl)

theorem covered_range (v : Base29 1) (hn : n=28 ∨ 32 ≤ n) : Restricted n 7 := by
  rcases hn with rfl|u
  · exact seven_boundary
  · exact restricted32 (to_ordinary v) u

theorem seven_covered_count (v : Base29 1) (hn : 32 ≤ n) :
    (restrictedLayer n 7 (coveredOut n 7)).card =
      n.choose 2 * ((n-2) * (n-3).choose 7) := by
  have t := number_at_maximum (r:=7) (n:=n) (by decide) (by omega)
    (restricted32 (to_ordinary v) hn)
  rw [t,population,if_neg (by omega),if_neg (by omega),if_neg (by decide),Nat.add_zero]

theorem seven_fk (v : Base29 1) (hn : n=28 ∨ 32 ≤ n) :
    exactlyThree n 7 = fkValue n 7 ∧ exactlyThree n 7 = coveredOut n 7 ∧
    ∀ F : Finset (Finset (Fin n)),
    ((∀ a ∈ F, a.card = 7) ∧ F.HasHypergraphMatching 3 ∧ ¬F.HasHypergraphMatching 4 ∧
      (∀ C : Finset (Fin n), C.card = 3 → ∃ A ∈ F, Disjoint A C) ∧
      F.card = exactlyThree n 7) ↔ Models F 7 := by
  have h := covered_range v hn
  have e := exact_matching_number (by omega) (by omega) h.1
  exact ⟨e.trans (fk_identity (by decide) (by omega) h.1).symm,
    e.trans (use_covered (by omega) h.1).symm,models_three (by decide) (by omega) h⟩

theorem seven_covered_equality (v : Base29 1) (hn : 32 ≤ n) (F : Finset (Finset (Fin n))) :
    ((∀ a ∈ F, (a : Finset (Fin n)).card = 7) ∧ ¬F.HasHypergraphMatching 4 ∧
      (∀ C : Finset (Fin n), C.card = 3 → ∃ a ∈ F, Disjoint a C) ∧ F.card = coveredOut n 7) ↔
      ∃ (L : Finset (Fin n)) (c : Fin n) (E : Finset (Fin n)),
        L.card = 2 ∧ c ∉ L ∧ E.card = 7 ∧ Disjoint E (insert c L) ∧
        ∀ a : Finset (Fin n), a ∈ F ↔ a.card = 7 ∧
          (¬Disjoint a L ∨ (c ∈ a ∧ ¬Disjoint a E) ∨ a = E) := by
  have x := restricted32 (to_ordinary v) hn
  rw [use_covered (by omega) x.1]
  have z : ((∀ a ∈ F, a.card = 7) ∧ ¬F.HasHypergraphMatching 4 ∧
      (∀ C : Finset (Fin n), C.card = 3 → ∃ a ∈ F, Disjoint a C) ∧ F.card = expected n 7) ↔
      Models F 7 := by
    rw [← x.2 F]
    exact ⟨fun t => ⟨⟨t.1,t.2.1⟩,(misses_iff (by omega) F).mp t.2.2.1,t.2.2.2⟩,
      fun t => ⟨t.1.unif,t.1.free,(misses_iff (by omega) F).mpr t.2.1,t.2.2⟩⟩
  rw [z,Models,if_neg (by omega),if_neg (by omega)]
  exact raw_mixed (by decide)

#print axioms seven_boundary
#print axioms covered_range
#print axioms seven_covered_count
#print axioms seven_fk
#print axioms seven_covered_equality
end Four.Next
