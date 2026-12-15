import Nivel5
import Caso6

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}

lemma level6 : ∀ n ≥ 25, Claim n 6 (star n 6) := by
  apply raise (by decide) (by decide)
  · exact upper6
  · intro n hn
    exact level5 n (by omega)

theorem sharp6 (hn : 25 ≤ n) : Sharp n 6 (star n 6) :=
  ⟨level6 n hn,lowerStar (by omega) _⟩

#print axioms sharp6
end Four
