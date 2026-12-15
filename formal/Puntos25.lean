import Recinto
import ImpinAPlus
import ImpoutBPlus
import ImpinCPlus
import ImpoutCPlus

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem within25 : Within 25 6 100799 := by
  intro F G ho
  by_cases late : face 25 135928265265033639439233275322491472558686208 ∈ F
  · exact Or.inl (G.support (m:=23) late (by rfl) (by decide +kernel))
  right
  have hZ := G.excludes_face (w:=135928263893602699186104285933290188311625728) late (by rfl) (by rfl) (by rfl)
  have hE := G.out0 (z:=135928351686281893434122473280899759927984128) ho (by rfl) (by decide +kernel)
  by_cases hA : face 25 135928351664853366716047866487465143628464128 ∈ F
  · exact ImpinAPlus.solve G hA hZ late
  by_cases hB : face 25 135928351686276661860216769458438820675452928 ∈ F
  · by_cases hC : face 25 135928351686276661859904943372754890132553728 ∈ F
    · exact ImpinCPlus.solve G hB hC hA hZ
    · exact ImpoutCPlus.solve G hB hA hC hZ
  · exact ImpoutBPlus.solve G hE hA hB hZ

theorem result25 :
    NontrivialValue 25 6 100947 ∧
     ∀ F : Family 25, Game F 6 → (outs F).Nonempty →
     F.card = 100947 → F = clique 25 6 :=
  within_result (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) within25

#print axioms within25
#print axioms result25
end Four
