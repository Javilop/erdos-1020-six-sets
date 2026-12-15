import SeisMejorado
import Avance33

open Finset Erdos1020Proof
namespace Four.Next
variable {n d e : ℕ}
set_option maxHeartbeats 1500000
set_option Elab.async false

/-- At each step either the exterior is small, or the link has
    many exterior members, or three distinct witnesses block it. -/
theorem six_step (room : 26 ≤ n) (base : ManyGap n 6 d)
    (sparse : n+1 ≤ e)
    (large : twoLoss (n-10) 3 + d + 365 ≤ penalty n 5 + e)
    (few : twoLoss (n-10) 3 + d + 1 ≤ threeLoss (n-10) 3 + e) :
    ManyGap (n+1) 6 e := by
  intro F G two
  by_cases sm : (outs F).card ≤ n+1
  · have h := many_own (k:=4) G (by omega) two
    rw [show 4+2=6 by rfl] at h
    have eq : penalty (n+1) 6 = twoLoss (n+1-(4+6)) 4 := by
      unfold penalty twoLoss
      change ((n+1)-9).choose 5 + ((n+1)-10).choose 4 =
        ((n+1)-10).choose 5 + 2*((n+1)-10).choose 4
      rw [show (n+1)-9 = (n+1)-10+1 by omega,Nat.choose_succ_succ,show Nat.succ 4 = 5 by rfl]
      omega
    rw [eq]
    omega
  have h0 := base _ (deletion_game6 G room) (deletion_pair (k:=5) G (by omega) two)
  have link : (part F true).card + twoLoss (n-10) 3 + d ≤ star n 5 + e := by
    by_cases many : 2 ≤ (outs (part F true)).card
    · have h := five_improved n (by omega) _ (link_game6 G room) many
      omega
    have width : n < (outs (part F false)).card := by
      have u := split_card (outs F)
      rw [← outs_part F false (by omega),← outs_part F true (by omega)] at u
      omega
    have v := three_in_link6 G room width
    omega
  have q := passage (k:=3) (n:=n) (by omega)
  change penalty (n+1) 6 = penalty n 6 + twoLoss (n-10) 3 at q
  rw [q,star_pascal (r:=5) (by omega),show 5+1 = 6 by rfl]
  have := split_card F
  omega

theorem six_42 : ∀ n ≥ 29, ManyGap n 6 42 := by
  have a := six_improved 26 (by decide)
  have b := six_step (e:=1386) (by decide) a (by decide) (by decide +kernel) (by decide +kernel)
  have c := six_step (e:=799) (by decide) b (by decide) (by decide +kernel) (by decide +kernel)
  have h := six_step (e:=42) (by decide) c (by decide) (by decide +kernel) (by decide +kernel)
  exact many_up (k:=3) (by decide) (by decide) h (fun j hj => first_5 j (by omega))

#print axioms six_step
#print axioms six_42
end Four.Next
