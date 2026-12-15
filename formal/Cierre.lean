import Enunciado
import Nivel6
import Unico
import Margen6

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}

variable {F : Family n}

/-- The whole sixth layer when four pairwise disjoint sets are forbidden. -/
theorem erdos6 (n : ℕ) : Sharp n 6 (erdos n 6) := exact_formula (by decide) level6 n

/-- The r = 6, k = 4 instance with the definitions of Formal Conjectures. -/
theorem erdos_1020_6_4 (n : ℕ) (hn : 6 * 4 - 1 ≤ n) :
    Erdos1020.f n 6 4 =
      max ((6 * 4 - 1 : ℕ).choose 6) (n.choose 6 - (n - 4 + 1).choose 6) :=
  erdos_forms (by decide) hn (erdos6 n)

theorem lts_even_six (n : ℕ) (_lo : 4 * 6 < n)
    (_hi : 2 * n < 11 * 6 + 8) (_hi2 : 2 * n < 13 * 6 - 7) :
    Erdos1020.f n 6 4 ≤ max ((4 * 6 - 1 : ℕ).choose 6) (n.choose 6 - (n-3).choose 6) := by
  simpa only [show n - 4 + 1 = n - 3 by omega] using (erdos_1020_6_4 n (by omega)).le

theorem f25 : Erdos1020.f 25 6 4 = 102487 :=
  (as_in_FC (sharp6 (n := 25) le_rfl)).trans (by decide +kernel)

theorem extremizers6 (hn : 25 ≤ n)
    (u : ∀ a ∈ F, a.card = 6) (f : ¬HasMatching F 4) :
    F.card = n.choose 6 - (n-3).choose 6 ↔
      ∃ C : Finset (Fin n), C.card = 3 ∧
        ∀ a : Finset (Fin n), a ∈ F ↔ a.card = 6 ∧ ¬Disjoint a C := by
  change F.card = star n 6 ↔ _
  rw [only_stars (r := 6) (by omega) (by decide) (stable6 _ hn) u f]
  simp only [Finset.ext_iff,meet_mem]

theorem distance6 (hn : 25 ≤ n) (G : Game F 6) :
    distance F (meetFamily (segment n 3) 6) + 200 * F.card ≤ 200 * star n 6 :=
  dist_bound (by omega) (stable6 _ hn) G

#print axioms erdos6
#print axioms erdos_1020_6_4
#print axioms f25
#print axioms lts_even_six
#print axioms extremizers6
#print axioms distance6
end Four
