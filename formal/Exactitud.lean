import PrefijoReal
import Textos

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

/-- The order on the ground set is fixed throughout. Only values on
    r-subsets enter the program or the uniqueness claim. -/
def winner (n r : ℕ) : Edge n → ℝ :=
  if n < 4*r then initial n else
  if n = 4*r then initial (n-1) else central

theorem realizes (hr : 3 ≤ r) (n : ℕ) :
    Local (winner n r) r ∧ size (winner n r) r = (target n r:ℝ) := by
  unfold winner target
  by_cases lt : n < 4*r
  · rw [if_pos lt,if_pos lt]
    exact ⟨initial_local le_rfl lt,initial_size le_rfl r⟩
  rw [if_neg lt,if_neg lt]
  by_cases eq : n = 4*r
  · rw [if_pos eq,if_pos eq,← eq]
    exact ⟨initial_local (by omega) (by omega),initial_size (by omega) r⟩
  rw [if_neg eq,if_neg eq]
  have F := central_feasible (n:=n) (by omega) r
  exact ⟨⟨F.range,F.avoid⟩,central_size (by omega) _⟩

theorem maximum (hr : 3 ≤ r) (hr' : r ≤ 6) (G : Local x r) :
    size x r ≤ (target n r:ℝ) ∧ (size x r = (target n r:ℝ) →
       ∀ A : Edge n, A.card = r → x A = winner n r A) := by
  unfold winner target
  by_cases lt : n < 4*r
  · rw [if_pos lt,if_pos lt]
    exact G.short
  rw [if_neg lt,if_neg lt]
  by_cases eq : n = 4*r
  · rw [if_pos eq,if_pos eq,← eq]
    exact ⟨G.partition_upper (by omega) eq.symm,G.long (by omega) eq.symm⟩
  rw [if_neg eq,if_neg eq]
  have H := (fractional hr hr' (by omega) x G).2
  exact ⟨H.1,H.2.mp⟩

/-- All n, and no monotonicity assumption on x. The optimum is the
    ordinary matching number extremum of the reference formalization. -/
theorem exact_local (hr : 3 ≤ r) (hr' : r ≤ 6) (n : ℕ) :
    Local (winner n r) r ∧ size (winner n r) r = (Erdos1020.f n r 4:ℝ) ∧
    ∀ x : Edge n → ℝ, Local x r → size x r ≤ (Erdos1020.f n r 4:ℝ) ∧
      (size x r = (Erdos1020.f n r 4:ℝ) ↔
       ∀ A : Edge n, A.card = r → x A = winner n r A) := by
  rw [(ordinary hr hr' n).2]
  obtain ⟨g,e⟩ := realizes hr n
  refine ⟨g,e,fun x G => ⟨(maximum hr hr' G).1,(maximum hr hr' G).2,?_⟩⟩
  intro eq
  exact (sum_congr rfl fun A ha => eq A (mem_powersetCard.mp ha).2).trans e

#print axioms Four.LP.realizes
#print axioms Four.LP.maximum
#print axioms Four.LP.exact_local

end LP

end Four
