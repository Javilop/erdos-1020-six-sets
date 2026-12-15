import Induccion
import Caso5

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}

lemma level5 : ∀ n ≥ 21, Claim n 5 (star n 5) := by
  apply raise (by decide) (by decide)
  · exact upper5
  · intro n hn
    exact level4 n (by omega)

theorem sharp5 (hn : 21 ≤ n) : Sharp n 5 (star n 5) :=
  ⟨level5 n hn,lowerStar (by omega) _⟩

#print axioms sharp5
end Four
