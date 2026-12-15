import Excepcion
import Impl2
import ImpsinW
import ImpconY

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



set_option maxHeartbeats 0
set_option maxRecDepth 90000

lemma first_2 : ∀ n ≥ 16, Omit n 2 5 1 := by
  refine omit_up (k:=0) (by decide) (by decide) (by decide) ?_ (fun _ hn => omit_one (by omega))
  intro F G ho
  have v := Impl2.solve G (G.out0 ho (by rfl) (by decide +kernel))
  exact le_trans (Nat.add_le_add_right v _) (by decide +kernel)

lemma first_3 : ∀ n ≥ 16, Omit n 3 6 1 := by
  refine omit_up (k:=1) (by decide) (by decide) (by decide) ?_
    (fun _ hn => omit_raise (k:=0) (first_2 _ hn) (by omega))
  apply omit_base (k:=2) (by decide)
  intro F G many
  refine le_trans (Nat.add_le_add_right (show F.card ≤ 230 from ?_) _) (by decide +kernel)
  by_cases J : face 16 3753119801642978293741518848 ∈ F
  · by_cases Y : face 16 3772769643536397027156164608 ∈ F
    · exact (ImpconY.solve G Y).trans (by decide)
    · exact second_branch G J Y
  · exact (ImpsinW.solve G (G.out1 (by decide) many (by rfl) (by decide +kernel)) J).trans
      (by decide)

theorem result16 (hn : 16 ≤ n) : NontrivialValue n 3 (hmBound n 3) :=
  exact_hm (k:=2) (by decide) (by omega) (first_3 n hn)

#print axioms result16
end Four
