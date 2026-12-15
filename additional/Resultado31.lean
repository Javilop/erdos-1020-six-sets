import Exceso31

open Finset Erdos1020Proof
namespace Four.Next.Window
variable {n m : ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option Elab.async false

def pivot := 2280499316764715563033253227448237003866714621083648
def mark := 2280499316764715563033254504687883965250754895413248

theorem join
    (yes : ∀ F : Family 29, Game F 6 → face 29 pivot ∈ F → F.card ≤ 220650)
    (no : ∀ F : Family 29, Game F 6 → face 29 mark ∈ F →
       face 29 pivot ∉ F → F.card ≤ 220650) : LinkClaim := by
  intro F g v
  by_cases h : face 29 pivot ∈ F
  · exact yes F g h
  · have u : face 29 mark = seed 29 6 := by decide +kernel
    exact no F g (u.symm ▸ v) h

theorem all_larger (v : Base29 1) (u : LinkClaim) (hn : 31 ≤ n) : Restricted n 7 := by
  by_cases sm : n = 31
  · subst n
    exact from_links (to_ordinary v) u
  exact restricted32 (to_ordinary v) (by omega)

theorem value (v : Base29 1) (u : LinkClaim) (hn : 31 ≤ n) :
    NontrivialValue n 7 (n.choose 7 - (n-3).choose 7 + 1 - (n-10).choose 6) := by
  have t := (all_larger v u hn).1
  rw [expected,if_neg (by omega),if_neg (by omega)] at t
  exact t

theorem number (v : Base29 1) (u : LinkClaim) (hn : 31 ≤ n) :
    (restrictedLayer n 7 (coveredOut n 7)).card =
      n.choose 2 * ((n-2) * (n-3).choose 7) := by
  have t := number_at_maximum (r:=7) (n:=n) (by decide) (by omega)
    (all_larger v u hn)
  rw [t,population,if_neg (by omega),if_neg (by omega),if_neg (by decide),Nat.add_zero]

theorem matching_three (v : Base29 1) (u : LinkClaim) (hn : n=28 ∨ 31 ≤ n) :
    exactlyThree n 7 = fkValue n 7 ∧ exactlyThree n 7 = coveredOut n 7 ∧
    ∀ F : Finset (Finset (Fin n)),
    ((∀ a ∈ F, a.card = 7) ∧ F.HasHypergraphMatching 3 ∧ ¬F.HasHypergraphMatching 4 ∧
      (∀ C : Finset (Fin n), C.card = 3 → ∃ A ∈ F, Disjoint A C) ∧
      F.card = exactlyThree n 7) ↔ Models F 7 := by
  have h : Restricted n 7 := by
    rcases hn with rfl|b
    · exact seven_boundary
    exact all_larger v u b
  have e := exact_matching_number (by omega) (by omega) h.1
  exact ⟨e.trans (fk_identity (by decide) (by omega) h.1).symm,
    e.trans (use_covered (by omega) h.1).symm,models_three (by decide) (by omega) h⟩

theorem classification (v : Base29 1) (u : LinkClaim) (hn : 31 ≤ n) (F : Finset (Finset (Fin n))) :
    ((∀ a ∈ F, (a : Finset (Fin n)).card = 7) ∧ ¬F.HasHypergraphMatching 4 ∧
      (∀ C : Finset (Fin n), C.card = 3 → ∃ a ∈ F, Disjoint a C) ∧ F.card = coveredOut n 7) ↔
      ∃ (L : Finset (Fin n)) (c : Fin n) (E : Finset (Fin n)),
        L.card = 2 ∧ c ∉ L ∧ E.card = 7 ∧ Disjoint E (insert c L) ∧
        ∀ a : Finset (Fin n), a ∈ F ↔ a.card = 7 ∧
          (¬Disjoint a L ∨ (c ∈ a ∧ ¬Disjoint a E) ∨ a = E) := by
  have x := all_larger v u hn
  rw [use_covered (by omega) x.1]
  have z : ((∀ a ∈ F, a.card = 7) ∧ ¬F.HasHypergraphMatching 4 ∧
      (∀ C : Finset (Fin n), C.card = 3 → ∃ a ∈ F, Disjoint a C) ∧ F.card = expected n 7) ↔
      Models F 7 := by
    rw [← x.2 F]
    exact ⟨fun t => ⟨⟨t.1,t.2.1⟩,(misses_iff (by omega) F).mp t.2.2.1,t.2.2.2⟩,
      fun t => ⟨t.1.unif,t.1.free,(misses_iff (by omega) F).mpr t.2.1,t.2.2⟩⟩
  rw [z,Models,if_neg (by omega),if_neg (by omega)]
  exact raw_mixed (by decide)

theorem count (v : Base29 1) (u : LinkClaim) (hn : 31 ≤ n) (hm : expected n 7 ≤ m) :
    (allAt n 7 m).card = n.choose 3 * (star n 7).choose m +
      if m = expected n 7 then population n 7 else 0 :=
  through_restricted (by decide) (all_larger v u hn) (by omega) hm

theorem numbers (v : Base29 1) (u : LinkClaim) :
    coveredOut 31 7 = 1391272 ∧
    (restrictedLayer 31 7 (coveredOut 31 7)).card = 15966779400 := by
  refine ⟨?_,?_⟩
  · exact (use_covered (by decide) (value v u
      (by decide : 31 ≤ (31:ℕ)))).trans (by decide +kernel)
  · exact (number v u (by decide : 31 ≤ (31:ℕ))).trans (by decide +kernel)

/-- At the restricted threshold the extra term counts precisely those
    families with no three-point transversal. -/
theorem labelled (v : Base29 1) (u : LinkClaim) (hm : 1391272 ≤ m) :
    (allAt 31 7 m).card = 4495 * (1445535 : ℕ).choose m +
    if m = 1391272 then 15966779400 else 0 := by
  have t : expected 31 7 = 1391272 := by decide +kernel
  have a := count v u (n:=31) (m:=m) le_rfl (t.le.trans hm)
  rw [t,show Nat.choose 31 3 = 4495 by decide +kernel,
    show star 31 7 = 1445535 by decide +kernel,
    show population 31 7 = 15966779400 by decide +kernel] at a
  exact a

#print axioms join
#print axioms all_larger
#print axioms value
#print axioms number
#print axioms matching_three
#print axioms classification
#print axioms count
#print axioms numbers
#print axioms labelled
end Four.Next.Window
