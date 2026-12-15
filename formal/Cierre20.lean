import Cierre16
import Impd40
import Impd41

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

lemma first_4 : ∀ n ≥ 20, Omit n 4 7 1 := by
  refine omit_up (k:=2) (by decide) (by decide) (by decide) ?_
    (fun _ hn => omit_raise (k:=1) (first_3 _ (by omega)) (by omega))
  apply omit_base (k:=3) (by decide)
  intro F G many
  refine le_trans (Nat.add_le_add_right (show F.card ≤ 2179 from ?_) _) (by decide +kernel)
  by_cases X : face 20 84395428303799310123711773240721408 ∈ F
  · exact Impd41.solve G X
  · exact Impd40.solve G (G.out1 (by decide) many (by rfl) (by decide +kernel)) X

theorem result20 (hn : 20 ≤ n) : NontrivialValue n 4 (hmBound n 4) :=
  exact_hm (k:=3) (by decide) (by omega) (first_4 n hn)

#print axioms result20
end Four
