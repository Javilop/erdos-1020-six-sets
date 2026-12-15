import Cierre20
import Impd50
import Impd51

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

lemma first_5 : ∀ n ≥ 23, Omit n 5 8 1 := by
  refine omit_up (k:=3) (by decide) (by decide) (by decide) ?_
    (fun _ hn => omit_raise (k:=2) (first_4 _ (by omega)) (by omega))
  apply omit_base (k:=4) (by decide)
  intro F G many
  refine le_trans (Nat.add_le_add_right (show F.card ≤ 16780 from ?_) _) (by decide +kernel)
  by_cases X : face 23 27654693946589277251268641905576346124288 ∈ F
  · exact Impd51.solve G X
  · exact Impd50.solve G (G.out1 (by decide) many (by rfl) (by decide +kernel)) X

theorem result23 (hn : 23 ≤ n) : NontrivialValue n 5 (hmBound n 5) :=
  exact_hm (k:=4) (by decide) (by omega) (first_5 n hn)

#print axioms result23
end Four
