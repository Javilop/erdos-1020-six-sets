import Propagar6
import MaxHM
import Impia
import Impib
import Impob

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


theorem loss6 : ∀ n ≥ 26, Omit n 6 9 1 := by
  apply propagate6
  intro F G ext
  by_cases x : face 26 8699414507922041098040496012166417316212375552 ∈ F
  · exact Impia.solve G x
  by_cases y : face 26 8699060527839524820666396725364031558615564288 ∈ F
  · exact Impib.solve G y x
  · exact Impob.solve G ext x y

theorem result26up (hn : 26 ≤ n) :
    NontrivialValue n 6 (star n 6 + 1 - (n-9).choose 5) :=
  exact_hm (k:=5) (by decide) (by omega) (loss6 n hn)

theorem result26 : NontrivialValue 26 6 123096 := by
  have h := result26up (n:=26) le_rfl
  have e : star 26 6 + 1 - Nat.choose (26-9) 5 = 123096 := by decide +kernel
  exact e ▸ h

#print axioms result26up
#print axioms result26
end Four
