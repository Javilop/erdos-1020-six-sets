import Tamiz
import Impa400
import Impa401
import Impa41

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000
theorem result18 :
    NontrivialValue 18 4 1575 ∧
     ∀ F : Family 18, Game F 4 → (outs F).Nonempty →
     F.card = 1575 → F = seven 18 4 := by
  refine seven_of_branches (k:=3) (z:=20522609270956821034745617973248) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by rfl) (by decide +kernel) ?_
  intro F G many noW
  have E := G.out1 (z:=20604352613233442970289284841472) (by decide) many (by rfl) (by decide +kernel)
  refine lt_of_le_of_lt (b := 1574) ?_ (by decide)
  by_cases h : face 18 20604352613232253448101992333312 ∈ F
  · exact Impa41.solve G h noW
  · by_cases s : face 18 20604352613232253448171819368448 ∈ F
    · exact Impa401.solve G s noW h
    · exact Impa400.solve G E noW h s

#print axioms result18
end Four
