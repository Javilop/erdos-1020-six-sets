import SeisPaso
import ForzarMarcas
import FronteraSiete

open Finset Erdos1020Proof
namespace Four.Next
variable {n q l m : ℕ}
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem marks_in_link {H : Family (n+1)} (G : Game H 7) (room : 29 ≤ n)
    (wide : 7*n < (outs (part H false)).card) :
    (part H true).card + markLoss (n-12) ≤ star n 6 + (outs (part H true)).card := by
  have g := deletion_game G room
  have a : ¬ (∀ a ∈ outs (part H false), 6 ≤ occ a 10) :=
    fun h => (Nat.not_le_of_lt wide) (six_in_seven g (by omega) h)
  push Not at a
  obtain ⟨v,hv,small⟩ := a
  have bl (R : Edge n) (p : R ∈ (fourMarks n).powersetCard 2) :
      Blocks (part H true) (strip n 12 \ R) :=
    G.blocks_link (by omega) (fill_marks g (by omega) hv (by omega) p)
  have h := marked_holes (t:=n-12) (strip_away 12)
    (by rw [strip_count (by decide) (by omega)]; omega)
    (by omega) (marks_size (by omega)) sdiff_subset bl
  have e := holes_and_outs (part H true) (link_game G room).uniform (by omega)
  omega

theorem gain_marks (room : 29 ≤ n) (base : margin7 n q)
    (sparse : q+l+(7*n+1) ≤ twoLoss (n+1-(5+6)) 5)
    (many : l+42 ≤ penalty n 6)
    (few : l+1 ≤ markLoss (n-12)) :
    margin7 (n+1) (q+l) := by
  intro F G two
  by_cases small : (outs F).card ≤ 7*n+1
  · have w := many_own (k:=5) G (by omega) two
    rw [show 5 + 2 = 7 by rfl] at w
    omega
  have d := deletion_game G room
  have h0 := base _ d (deletion_pair (k:=6) G (by omega) two)
  have h1 : (part F true).card + l ≤ star n 6 := by
    by_cases large : 2 ≤ (outs (part F true)).card
    · have h := six_42 n room _ (link_game G room) large
      omega
    · have u := split_card (outs F)
      rw [← outs_part F false (by omega),← outs_part F true (by omega)] at u
      have h := marks_in_link G room (by omega)
      omega
  rw [star_pascal (r:=6) (by omega),show 6+1 = 7 by rfl]
  have := split_card F
  omega

theorem mark_margins (v : Claim 29 7 902980) :
    margin7 30 18563 ∧ margin7 31 43715 ∧ margin7 32 75992 := by
  have a : margin7 29 0 := by
    intro F G _
    rw [show star 29 7 = 902980 by decide +kernel]
    exact v F G.uniform G.free
  have b := gain_marks (l:=18563) (by decide) a (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c := gain_marks (l:=25152) (by decide) b (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d := gain_marks (l:=32277) (by decide) c (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨b,c,d⟩

theorem restricted32 (v : Claim 29 7 902980) (hn : 32 ≤ n) : Restricted n 7 := by
  have init : ManyGap 32 7 18970 := by
    intro F G h
    have := (mark_margins v).2.2 _ G h
    rw [show penalty 32 7 = 94962 by decide +kernel]
    omega
  have all := many_up (k:=4) (by decide) (by decide) init (fun j hj => loss6 j (by omega)) n hn
  refine seven_restricted (by omega) all ?_
  exact le_trans (b:=Nat.choose 21 5) (by decide +kernel) (Nat.choose_le_choose _ (by omega))

theorem total32 (v : Claim 29 7 902980) (hn : 32 ≤ n) (hm : expected n 7 ≤ m) :
    (allAt n 7 m).card = n.choose 3 * (star n 7).choose m +
      if m = expected n 7 then population n 7 else 0 :=
  through_restricted (by decide) (restricted32 v hn) (by omega) hm

theorem restricted_value32 (v : Base29 1) (hn : 32 ≤ n) :
    NontrivialValue n 7 (n.choose 7 - (n-3).choose 7 + 1 - (n-10).choose 6) := by
  have t := (restricted32 (to_ordinary v) hn).1
  rw [expected,if_neg (by omega),if_neg (by omega)] at t
  exact t

#print axioms marks_in_link
#print axioms gain_marks
#print axioms mark_margins
#print axioms restricted32
#print axioms total32
#print axioms restricted_value32
end Four.Next
