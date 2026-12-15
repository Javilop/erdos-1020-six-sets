import Cortes31
import Bandas

open Finset Erdos1020Proof
namespace Four.Next.Window
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option Elab.async false

/-- Only one membership constraint is needed for the rank-six certificates. -/
def LinkClaim : Prop :=
  ∀ L : Family 29, Game L 6 → seed 29 6 ∈ L → L.card ≤ 220650

theorem six_tail (h : LinkClaim) {L : Family 29} (G : Game L 6)
    (u : seed 29 6 ∈ L) : L.card + 24140 ≤ star 29 6 := by
  have b := h L G u
  rw [show star 29 6 = 244790 by decide +kernel]
  omega

/-- Delete the last point in the thirty-point section avoiding point 30. -/
theorem first_slice (base : Claim 29 7 902980) (h : LinkClaim)
    {A : Family 30} (G : Game A 7) (v : seed 30 7 ∈ A) :
    A.card + 24140 ≤ star 30 7 := by
  have g := deletion_game G (by decide)
  have l := link_game G (by decide)
  have b : (part A false).card ≤ star 29 7 := by
    rw [show star 29 7 = 902980 by decide +kernel]
    exact base _ g.uniform g.free
  have c : (part A true).card + 24140 ≤ star 29 6 := by
    by_cases large : 1176 < (outs (part A true)).card
    · exact six_tail h l (plenty l (by decide) (by decide) (by
        rw [show 56 * Nat.choose (29-8) (6-5) = 1176 by decide +kernel]
        exact large))
    have z := six_holes G g l (Or.inl rfl) (seed_restrict (Or.inr rfl) (Or.inl rfl) v)
    rw [show need (29-14) = 26313 by decide +kernel] at z
    omega
  have s := split_card A
  have w : star 30 7 = star 29 7 + star 29 6 := star_pascal (r:=6) (n:=29) (by decide)
  omega

/-- In a rank-six link containing the seed we can split again. Its
    deletion satisfies the auxiliary certificate, and its own link has
    the rank-five gap, with or without an exterior member. -/
theorem seeded_link (h : LinkClaim) {L : Family 30} (G : Game L 6)
    (u : seed 30 6 ∈ L) :
    L.card + 30124 ≤ star 30 6 := by
  have g := deletion_game6 G (by decide)
  have l := link_game6 G (by decide)
  have u' := seed_restrict (Or.inl rfl) (Or.inl rfl) u
  have b := six_tail h g u'
  have c : (part L true).card + 5984 ≤ star 29 5 := by
    by_cases z : (outs (part L true)).card = 0
    · exact five_covered G g l u' z
    have q := first_5 29 (by decide) _ l (card_pos.mp (by omega))
    rw [show Nat.choose (29-8) (5-1) = 5985 by decide +kernel] at q
    omega
  have s := split_card L
  have w : star 30 6 = star 29 6 + star 29 5 := star_pascal (r:=5) (n:=29) (by decide)
  omega

/-- The extra free point in the second slice strengthens the hole bound
    from 26,313 to 33,628, enough to deal directly with a sparse link. -/
theorem second_slice (h : LinkClaim) {F : Family 31} (G : Game F 7)
    (v : seed 30 7 ∈ part F false) :
    (part F true).card + 30124 ≤ star 30 6 := by
  have g := deletion_game G (by decide)
  have l := link_game G (by decide)
  by_cases large : 1232 < (outs (part F true)).card
  · exact seeded_link h l (plenty l (by decide) (by decide) (by
      rw [show 56 * Nat.choose (30-8) (6-5) = 1232 by decide +kernel]
      exact large))
  have z := six_holes G g l (Or.inr rfl) v
  rw [show need (30-14) = 33628 by decide +kernel] at z
  omega

/-- Separating the one-exterior family from all families with two or more
    exterior members on thirty-one points. -/
theorem margin31 (base : Claim 29 7 902980) (h : LinkClaim) :
    margin7 31 54264 := by
  intro F G two
  by_cases small : (outs F).card ≤ 15504
  · have c := many_own (k:=5) G (by decide) two
    rw [show twoLoss (31-(5+6)) 5 = 69768 by decide +kernel,
      show 5+2=7 by rfl] at c
    omega
  have p := plenty G (by decide) (by decide) (by
    rw [show 56 * Nat.choose (31-8) (7-5) = 14168 by decide +kernel]
    omega)
  have v := seed_restrict (Or.inr rfl) (Or.inr rfl) p
  have a := first_slice base h (deletion_game G (by decide)) v
  have b := second_slice h G v
  have s := split_card F
  have w : star 31 7 = star 30 7 + star 30 6 := star_pascal (r:=6) (n:=30) (by decide)
  omega

theorem from_links (base : Claim 29 7 902980) (h : LinkClaim) :
    Restricted 31 7 := by
  apply seven_restricted (d:=15504) (by decide) _ (by decide +kernel)
  intro F G two
  have k := margin31 base h _ G two
  rw [show penalty 31 7 = 69768 by decide +kernel]
  omega

#print axioms first_slice
#print axioms seeded_link
#print axioms second_slice
#print axioms margin31
#print axioms from_links
end Four.Next.Window
