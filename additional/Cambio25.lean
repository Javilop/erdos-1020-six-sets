import CuentasTotales

open Finset
namespace Four.Next
set_option maxHeartbeats 600000

lemma jump {A B C D : ℕ} (h : C ≤ B) (d : B-C = D) :
    A * B.choose C + 300 * C.choose C = A * B.choose D + 300 := by
  subst D
  rw [Nat.choose_self,mul_one,Nat.choose_symm h]

theorem transition25 :
    (allAt 25 6 100947).card = 2300 * (102487 : ℕ).choose 1540 + 300 := by
  have h : 100947 ≤ 102487 := by decide
  exact (total25 100947 (by decide)).trans (jump (A:=2300) (D:=1540) h (by decide))

#print axioms transition25
end Four.Next
