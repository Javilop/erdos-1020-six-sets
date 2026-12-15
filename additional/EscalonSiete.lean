import Cierre

open Finset Erdos1020Proof
namespace Four.Next
set_option maxHeartbeats 0

/-- No increase in the excess, even when the previous bound is not sharp. -/
theorem rank_seven_step {n d : ℕ} (hn : 29 ≤ n)
    (base : Claim n 7 (star n 7 + d)) :
    Claim (n+1) 7 (star (n+1) 7 + d) := by
  apply close (by decide)
  intro F G
  have cap : 4*7 ≤ n+1 := by omega
  have h0 := base (part F false) (by
    intro a ha
    simpa [lifted] using G.uniform _ (mem_part.mp ha)) (part_free G cap false)
  have h1 := level6 n (by omega) (part F true) (by
    intro a ha
    have v := G.uniform _ (mem_part.mp ha)
    simp [lifted] at v
    exact v) (part_free G cap true)
  have h := split_card F
  rw [star_pascal (r := 6) (by omega), show 6 + 1 = 7 by rfl]
  omega

theorem rank_seven_bound {d : ℕ} (base : Claim 29 7 (902980+d)) :
    ∀ n ≥ 29, Claim n 7 (star n 7 + d) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rwa [show star 29 7 = 902980 by decide +kernel]
  | succ k hk hi => exact rank_seven_step hk hi

theorem rank_seven_iff :
    (∀ n, Sharp n 7 (erdos n 7)) ↔ Claim 29 7 902980 := by
  constructor
  · intro h
    have u := (h 29).1
    rwa [show erdos 29 7 = 902980 by decide +kernel] at u
  · intro base n
    exact exact_formula (r := 7) (by decide) (rank_seven_bound (d:=0) base) n

theorem seven_reference (base : Claim 29 7 902980) (n : ℕ) (hn : 27 ≤ n) :
    Erdos1020.f n 7 4 = max (Nat.choose 27 7) (n.choose 7 - (n-4+1).choose 7) :=
  erdos_forms (by decide) hn (rank_seven_iff.mpr base n)

#print axioms rank_seven_step
#print axioms rank_seven_bound
#print axioms rank_seven_iff
#print axioms seven_reference
end Four.Next
