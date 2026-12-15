import Cota13
import Impc3

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}

theorem result13 :
    NontrivialValue 13 3 165 ∧
     ∀ F : Family 13, Game F 3 → (outs F).Nonempty →
     F.card = 165 → F = clique 13 3 := by
  apply extremal13_of_cuts
  intro F G hE hZ
  exact Impc3.solve G hE hZ

#print axioms result13
end Four
