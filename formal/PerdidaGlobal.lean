import Escapar
import Cruces

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

theorem holes_all (hr : 0 < r) (hn : 4*r = n) (G : PartitionTests x r)
    (hp : i.val+1 = n) :
    holes x i r ≤ (3*(r:ℝ)+1)*(17*(r:ℝ)+1)*4*(((n-1).choose r:ℝ) - size x r) := by
  let A := segment n r
  have a : A.card = r := segment_count (by omega)
  let y (σ : Relabel n) := clippedLoss x i (A.map σ.toEmbedding)
  have w := ballot_whole hn
  have pos : 0 < ballot n r := by
    by_contra! h
    have := Nat.choose_pos (show r ≤ n by omega)
    rw [show ballot n r = 0 by omega,mul_zero] at w
    omega
  have upper : (ballot n r:ℝ) * permCost r y ≤
      (n.choose r:ℝ)*(17*(r:ℝ)+1)*partBudget x r := by
    rw [← paid_total]
    apply (sum_le_sum (s:=layer n r)
      (fun Z h => clipped_forced hr hn G hp a (mem_powersetCard.mp h).2)).trans_eq
    rw [← sum_mul,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
    rw [show (layer n r).card = n.choose r by simp [layer]]
    congr 1
    linarith only [average_overlap hr hn a]
  have eq : permCost r y = (Fintype.card (Relabel n):ℝ)*holes x i r := by
    rw [← clipped_sum]
    exact visits (clippedLoss x i) a
  rw [eq,← w] at upper
  push_cast at upper
  apply le_of_mul_le_mul_left _
    (show (0:ℝ) < ballot n r by exact_mod_cast pos)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card (Relabel n) by
    exact_mod_cast Fintype.card_pos)
  rw [mul_left_comm]
  apply upper.trans_eq
  unfold partBudget
  ring

#print axioms Four.LP.holes_all

end LP

end Four
