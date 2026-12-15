import Recinto
import Impc4Plus

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem within17 : Within 17 4 1362 := by
  intro F G ho
  by_cases late : face 17 321942702551821735430310592512 ∈ F
  · exact Or.inl (G.support (m:=15) late (by rfl) (by decide +kernel))
  right
  have hZ := G.excludes_face (w:=321942697679538860746963156992) late (by rfl) (by rfl) (by rfl)
  have hE := G.out0 (z:=321943009581772546410753032192) ho (by rfl) (by decide +kernel)
  exact Impc4Plus.solve G hE hZ late

theorem result17 :
    NontrivialValue 17 4 1365 ∧
     ∀ F : Family 17, Game F 4 → (outs F).Nonempty →
     F.card = 1365 → F = clique 17 4 :=
  within_result (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) within17

#print axioms within17
#print axioms result17
end Four
