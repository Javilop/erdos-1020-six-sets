import Articulo
import Distancias
import Cima3
import Cima4
import Cima5
import Cima6
import Precedente
import Agujeros
import Plazos
import Rango25

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



/-- The nonzero worst ratio and every admissible layer up to the
    indicated number of deleted edges. -/
theorem top_interval (hr : 3 ≤ r) (hr' : r ≤ 6) : Band r ∧ UniqueSharp r := by
  interval_cases r
  · exact top3
  · exact top4
  · exact top5
  · exact top6

/-- All extremizers of the distance inequality with arbitrary point labels. -/
theorem stability_equality (hr : 3 ≤ r) (hr' : r ≤ 6) (hn : 4*r+1 ≤ n)
    (F : Family n) (L : Legal F r) :
    EqualityAt F r ↔ (∃ C : Edge n, C.card = 3 ∧ F = meetFamily C r) ∨
      (n = 4*r+1 ∧ CompleteType F r) :=
  eq_classification hr hr' hn (sharp_stability hr hr') (top_interval hr hr').2 L

theorem top_layer_size (hr : 3 ≤ r) (hr' : r ≤ 6) (hj : k ≤ width r) :
    (restrictedLayer (4*r+1) r ((4*r-1).choose r - k)).card =
      (4*r+1).choose (4*r-1) * ((4*r-1).choose r).choose k :=
  labelled_count hr hr' (top_interval hr hr').1 hj

#print axioms top_interval
#print axioms stability_equality
#print axioms top_layer_size

end Four
