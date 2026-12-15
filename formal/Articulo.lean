import Tabla3
import Tabla4
import Tabla5
import Tabla6

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



/-- Theorem 2. Optimal symmetric-difference constants for arbitrary families.
    The denominator is positive and all rational numbers are cross multiplied. -/
theorem sharp_stability (hr : 3 ≤ r) (hr' : r ≤ 6) : BestDistance r := by
  interval_cases r
  · exact best3
  · exact best4
  · exact best5
  · exact best6

/-- Theorem 4. The restricted maximum and both directions of equality,
    without a hypothesis of shiftedness. -/
theorem restricted_matching (hr : 3 ≤ r) (hr' : r ≤ 6) (hn : 4*r ≤ n) :
    Restricted n r := by
  interval_cases r
  · exact restricted3 n hn
  · exact restricted4 n hn
  · exact restricted5 n hn
  · exact restricted6 n hn

/-- The two concrete numbers in the abstract. -/
theorem at_twenty_five :
    Erdos1020.f 25 6 4 = 102487 ∧ NontrivialValue 25 6 100947 :=
  ⟨f25,result25.1⟩

#print axioms ordinary
#print axioms ordinary_reference
#print axioms ordinary_equality
#print axioms sharp_stability
#print axioms preliminary
#print axioms restricted_matching
#print axioms at_twenty_five
end Four
