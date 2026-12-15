import EnlaceDoble

open Finset Erdos1020Proof
namespace Four.Next
variable {n t r k m d : ℕ} {F : Family n}
set_option maxHeartbeats 1300000
set_option Elab.async false

/-- Potential for two or more exteriors. The second term accounts for
    the additional obstruction created by a second, neighbouring set. -/
def penalty (n r : ℕ) :=
  (n-(r+3)).choose (r-1) + (n-(r+4)).choose (r-2)

def ManyGap (n r d : ℕ) : Prop :=
  ∀ F : Family n, Game F r → 2 ≤ (outs F).card →
    F.card + penalty n r ≤ star n r + d

lemma passage (cap : 4*(k+3) ≤ n) :
    penalty (n+1) (k+3) = penalty n (k+3) + twoLoss (n-(k+7)) k := by
  let t := n-(k+7)
  have e : (n-(k+6)).choose (k+1) = t.choose k + t.choose (k+1) := by
    rw [show n-(k+6)=t+1 by unfold t; omega,Nat.choose_succ_succ]
  change ((n+1)-(k+6)).choose (k+2) + ((n+1)-(k+7)).choose (k+1) =
    (n-(k+6)).choose (k+2) + t.choose (k+1) + (t.choose (k+1)+2*t.choose k)
  rw [show n+1-(k+6)=n-(k+6)+1 by omega,
    show n+1-(k+7)=t+1 by unfold t; omega,Nat.choose_succ_succ,Nat.choose_succ_succ t k]
  simp only [Nat.succ_eq_add_one, show k+1+1 = k+2 from rfl]
  omega

lemma link_numeric (pos : 1 ≤ k) (cap : 4*(k+3) ≤ n) :
    twoLoss (n-(k+7)) k + 1 ≤ (n-(k+5)).choose (k+1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let t := n-(j.succ+7)
  have p := Nat.choose_pos (show j ≤ t by unfold t; omega)
  change t.choose (j+2)+2*t.choose (j+1)+1 ≤ (n-(j.succ+5)).choose (j+2)
  rw [show n-(j.succ+5)=t+1+1 by unfold t; omega, Nat.choose_succ_succ,
    Nat.choose_succ_succ t j, Nat.choose_succ_succ t (j+1)]
  simp only [Nat.succ_eq_add_one, show j+1+1 = j+2 from rfl]
  omega

theorem many_step (pos : 1 ≤ k) (cap : 4*(k+3) ≤ n)
    (base : ManyGap n (k+3) d) (link : Omit n (k+2) (k+5) 1) :
    ManyGap (n+1) (k+3) d := by
  intro F G many
  have gd : Game (part F false) (k+3) := by
    refine ⟨G.pos,part_shifted G.sh false,?_,part_free G (by omega) false⟩
    intro a ha
    simpa [lifted] using G.uniform _ (mem_part.mp ha)
  have gl : Game (part F true) (k+2) := by
    refine ⟨by omega,part_shifted G.sh true,?_,part_free G (by omega) true⟩
    intro a ha
    simpa [lifted] using G.uniform _ (mem_part.mp ha)
  have m0 := deletion_pair (k:=k+2) G (by omega) many
  have h0 := base _ gd m0
  have h1 : (part F true).card + twoLoss (n-(k+7)) k ≤ star n (k+2) := by
    by_cases ne : (outs (part F true)).Nonempty
    · have h := link _ gl ne
      change (part F true).card + (n-(k+5)).choose (k+1) ≤ star n (k+2)+1 at h
      have p := link_numeric pos cap
      omega
    · exact link_paired G cap m0 ne
  have v := split_card F
  rw [passage cap,star_pascal (r:=k+2) (by omega)]
  change F.card + (penalty n (k+3) + twoLoss (n-(k+7)) k) ≤ star n (k+3) + star n (k+2) + d
  omega

theorem many_up (pos : 1 ≤ k) (cap : 4*(k+3) ≤ m)
    (base : ManyGap m (k+3) d) (link : ∀ n ≥ m, Omit n (k+2) (k+5) 1) :
    ∀ n ≥ m, ManyGap n (k+3) d := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ a ha ih => exact many_step pos (by omega) ih (link a ha)

#print axioms many_up
end Four.Next
