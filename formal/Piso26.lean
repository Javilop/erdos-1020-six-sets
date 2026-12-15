import Subir
import Impu2
import Impu3
import Impu4
import Impu5

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


set_option maxHeartbeats 0
set_option maxRecDepth 90000

lemma aux1 : ∀ n ≥ 26, Omit n 1 9 0 :=
  fun _ hn => omit_one (by omega)

lemma aux2 : ∀ n ≥ 26, Omit n 2 9 0 := by
  refine omit_up (k:=0) (by decide) (by decide) (by decide) ?_ aux1
  intro F G ho
  have v := Impu2.solve G (G.out0 ho (by rfl) (by decide +kernel))
  exact le_trans (Nat.add_le_add_right v _) (by decide +kernel)

lemma aux3 : ∀ n ≥ 26, Omit n 3 9 0 := by
  refine omit_up (k:=1) (by decide) (by decide) (by decide) ?_ aux2
  intro F G ho
  have v := Impu3.solve G (G.out0 ho (by rfl) (by decide +kernel))
  exact le_trans (Nat.add_le_add_right v _) (by decide +kernel)

lemma aux4 : ∀ n ≥ 26, Omit n 4 9 0 := by
  refine omit_up (k:=2) (by decide) (by decide) (by decide) ?_ aux3
  intro F G ho
  have v := Impu4.solve G (G.out0 ho (by rfl) (by decide +kernel))
  exact le_trans (Nat.add_le_add_right v _) (by decide +kernel)

lemma aux5 : ∀ n ≥ 26, Omit n 5 9 0 := by
  refine omit_up (k:=3) (by decide) (by decide) (by decide) ?_ aux4
  intro F G ho
  have v := Impu5.solve G (G.out0 ho (by rfl) (by decide +kernel))
  exact le_trans (Nat.add_le_add_right v _) (by decide +kernel)

#print axioms aux5
end Four
