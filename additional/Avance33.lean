import EnlaceTriple
import Cierre23

open Finset Erdos1020Proof
namespace Four.Next
variable {n q l m : ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option Elab.async false

/-- Two distinct exteriors in rank six give a larger loss in the link. -/
theorem six_improved : ∀ n ≥ 26, ManyGap n 6 1821 := by
  refine many_up (k:=3) (by decide) (by decide) ?_ (fun _ hn => first_5 _ (by omega))
  intro F G two
  have ne : (outs F).Nonempty := card_pos.mp (by omega)
  have h := loss6 26 le_rfl _ G ne
  change F.card + Nat.choose 17 5 ≤ star 26 6 + 1 at h
  rw [show penalty 26 6 = Nat.choose 17 5 + 1820 by decide +kernel,
      ← Nat.add_assoc]
  have w := Nat.add_le_add_right h 1820
  rwa [Nat.add_assoc (star 26 6) 1 1820,show 1+1820=1821 by rfl] at w

def margin7 (n q : ℕ) : Prop :=
  ∀ F : Family n, Game F 7 → 2 ≤ (outs F).card → F.card + q ≤ star n 7

theorem gain_step (room : 29 ≤ n) (base : margin7 n q)
    (sparse : q+l+(n+1) ≤ twoLoss (n+1-(5+6)) 5)
    (many : l+1821 ≤ penalty n 6)
    (few : l+1 ≤ threeLoss (n-11) 4) :
    margin7 (n+1) (q+l) := by
  intro F G two
  by_cases small : (outs F).card ≤ n+1
  · have w := many_own (k:=5) G (by omega) two
    rw [show 5 + 2 = 7 by rfl] at w
    omega
  have d := deletion_game G room
  have h0 := base _ d (deletion_pair (k:=6) G (by omega) two)
  have h1 : (part F true).card + l ≤ star n 6 := by
    by_cases large : 2 ≤ (outs (part F true)).card
    · have h := six_improved n (by omega) _ (link_game G room) large
      omega
    · have h := three_in_link G room (by omega)
      omega
  rw [star_pascal (r:=6) (by omega),show 6+1 = 7 by rfl]
  have := split_card F
  omega

/-- The arithmetic needed for the start at 33 only requires the ordinary
    rank-seven upper bound at 29. No further optimizer data enter here. -/
theorem low_margins (v : Claim 29 7 902980) :
    margin7 30 17135 ∧ margin7 31 40390 ∧ margin7 32 70428 ∧ margin7 33 108731 := by
  have a : margin7 29 0 := by
    intro F G _
    rw [show star 29 7 = 902980 by decide +kernel]
    exact v F G.uniform G.free
  have b := gain_step (l:=17135) (by decide) a (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c := gain_step (l:=23255) (by decide) b (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d := gain_step (l:=30038) (by decide) c (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e := gain_step (l:=38303) (by decide) d (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨b,c,d,e⟩

theorem restricted33 (v : Claim 29 7 902980) (hn : 33 ≤ n) : Restricted n 7 := by
  have init : ManyGap 33 7 18550 := by
    intro F G h
    have := (low_margins v).2.2.2 _ G h
    rw [show penalty 33 7 = 127281 by decide +kernel]
    omega
  have all := many_up (k:=4) (by decide) (by decide) init (fun j hj => loss6 j (by omega)) n hn
  refine seven_restricted (by omega) all ?_
  exact le_trans (b:=Nat.choose 22 5) (by decide +kernel) (Nat.choose_le_choose _ (by omega))

theorem total33 (v : Claim 29 7 902980) (hn : 33 ≤ n) (hm : expected n 7 ≤ m) :
    (allAt n 7 m).card = n.choose 3 * (star n 7).choose m +
      if m = expected n 7 then population n 7 else 0 :=
  through_restricted (by decide) (restricted33 v hn) (by omega) hm

#print axioms six_improved
#print axioms gain_step
#print axioms low_margins
#print axioms restricted33
#print axioms total33
end Four.Next
