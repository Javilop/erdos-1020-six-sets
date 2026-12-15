import Recinto
import Impc50Plus
import Impc510Plus
import Impc511Plus

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem within21 : Within 21 5 11609 := by
  intro F G ho
  by_cases late : face 21 6751629113196531367314628547966926848 ∈ F
  · exact Or.inl (G.support (m:=19) late (by rfl) (by decide +kernel))
  right
  have hZ := G.excludes_face (w:=6751629031452882136871592352565690368) late (by rfl) (by rfl) (by rfl)
  have hE := G.out0 (z:=6751634264304334592527273886061166592) ho (by rfl) (by decide +kernel)
  by_cases hA : face 21 6751634264284377721853980144040148992 ∈ F
  · by_cases hB : face 21 6751629113216176411883652215962861568 ∈ F
    · exact Impc511Plus.solve G hA hB hZ late
    · exact Impc510Plus.solve G hA hZ hB
  · exact Impc50Plus.solve G hE hZ hA

theorem result21 :
    NontrivialValue 21 5 11628 ∧
     ∀ F : Family 21, Game F 5 → (outs F).Nonempty →
     F.card = 11628 → F = clique 21 5 :=
  within_result (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) within21

#print axioms within21
#print axioms result21
end Four
