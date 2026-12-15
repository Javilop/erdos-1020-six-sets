import Nivel5
import Frontera

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}

/-- The Erdős matching formula for prohibition of four disjoint edges.
Small n is included, with no truncation error at n < 4*r. -/
def erdos (n r : ℕ) :=
  if n < 4*r then n.choose r else
  max ((4*r-1).choose r) (n.choose r - (n-3).choose r)

lemma exact_formula (hr : 0 < r)
    (level : ∀ n ≥ 4*r+1, Claim n r (star n r)) (n : ℕ) :
    Sharp n r (erdos n r) := by
  unfold erdos
  split
  · next lt => exact small lt
  · next ge =>
    have hn : 3 ≤ n := by omega
    change Sharp n r (max ((4*r-1).choose r) (star n r))
    by_cases h : 4*r = n
    · have h0 := kleitman hr h
      obtain ⟨F,u,f,b⟩ := lowerStar hn r
      have le : star n r ≤ (4*r-1).choose r := by
        rw [← b, h]
        exact h0.1 F u f
      rw [max_eq_left le, h]
      exact h0
    · have h0 := level n (by omega)
      obtain ⟨F,u,f,b⟩ := lowerClique (n := n) (r := r) (4*r-1) (by omega) (by omega)
      have le : (4*r-1).choose r ≤ star n r := by
        rw [← b]
        exact h0 F u f
      rw [max_eq_right le]
      exact ⟨h0,lowerStar hn r⟩

theorem erdos3 (n : ℕ) : Sharp n 3 (erdos n 3) := exact_formula (by decide) level3 n
theorem erdos4 (n : ℕ) : Sharp n 4 (erdos n 4) := exact_formula (by decide) level4 n
theorem erdos5 (n : ℕ) : Sharp n 5 (erdos n 5) := exact_formula (by decide) level5 n

/-- User-facing statement with the two bounds and attainment explicit. -/
theorem erdos_5_4 (n : ℕ) (hn : 20 ≤ n) :
    (∀ F : Finset (Finset (Fin n)), (∀ a ∈ F, a.card = 5) →
      ¬ HasMatching F 4 → F.card ≤ max (Nat.choose 19 5) (n.choose 5 - (n-3).choose 5)) ∧
    ∃ F : Finset (Finset (Fin n)), (∀ a ∈ F, a.card = 5) ∧ ¬ HasMatching F 4 ∧
      F.card = max (Nat.choose 19 5) (n.choose 5 - (n-3).choose 5) := by
  have h := erdos5 n
  unfold erdos at h
  rw [if_neg (by omega)] at h
  exact h

#print axioms erdos5
#print axioms erdos_5_4
end Four
