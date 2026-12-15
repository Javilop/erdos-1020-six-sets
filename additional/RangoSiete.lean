import DobleInduccion
import TransferenciaSiete
import CuatroResultados
import Numero

open Finset Erdos1020Proof
namespace Four.Next
variable {n d : ℕ} {F : Family n}
set_option maxHeartbeats 1500000
set_option Elab.async false

/-- Two exterior members cost an additional binomial term, compared
    with one exterior member. No finite computation at 29 is used. -/
theorem paired_seven : ∀ n ≥ 28, ManyGap n 7 209442 := by
  refine many_up (k:=4) (by decide) (by decide) ?_ (fun j hj => loss6 j (by omega))
  intro F G _
  have a := (kleitman (n:=28) (r:=7) (by decide) (by decide)).1 F G.uniform G.free
  exact (Nat.add_le_add_right a _).trans (by decide +kernel)

theorem improved_paired_seven (v : Claim 29 7 (902980+d)) :
    ∀ n ≥ 29, ManyGap n 7 (35700+d) := by
  refine many_up (k:=4) (by decide) (by decide) ?_ (fun j hj => loss6 j (by omega))
  intro F G _
  have a := v F G.uniform G.free
  rw [show penalty 29 7 = 35700 by decide +kernel,
      show star 29 7 = 902980 by decide +kernel]
  omega

theorem general_gap_seven (hn : 28 ≤ n) (L : Legal F 7) (large : LargeCover F)
    (bound : ManyGap n 7 d) :
    F.card + (n-10).choose 6 ≤ star n 7 + max 1 (d - (n-11).choose 5) := by
  obtain ⟨G,sz,g,x⟩ := shifted_nontrivial (by omega) (by decide) L large
  by_cases many : 2 ≤ (outs G).card
  · have h := bound G g many
    change G.card + ((n-10).choose 6 + (n-11).choose 5) ≤ star n 7 + d at h
    omega
  · have h := Game.outside_cost (k:=6) g (by omega) x
    rw [Nat.sub_sub] at h
    change G.card + (n-10).choose 6 ≤ star n 7 + (outs G).card at h
    omega

theorem seven_close (hn : 35 ≤ n) (L : Legal F 7) (large : LargeCover F) :
    F.card + 10162 ≤ star n 7 := by
  have h := general_gap_seven (by omega) L large (paired_seven n (by omega))
  have a := Nat.choose_le_choose 6 (show 25 ≤ n-10 by omega)
  have b := Nat.choose_le_choose 5 (show 24 ≤ n-11 by omega)
  rw [show Nat.choose 25 6 = 177100 by decide +kernel] at a
  rw [show Nat.choose 24 5 = 42504 by decide +kernel] at b
  omega

theorem seven_restricted (hn : 30 ≤ n) (h : ManyGap n 7 d)
    (threshold : d ≤ (n-11).choose 5) : Restricted n 7 := by
  have many (A : Family n) (G : Game A 7) (two : 2 ≤ (outs A).card) :
      A.card + (n-10).choose 6 ≤ star n 7 := by
    have e := h A G two
    change A.card + ((n-10).choose 6 + (n-11).choose 5) ≤ star n 7 + d at e
    omega
  have om : Omit n 7 10 1 :=
    omit_base (k:=6) (by omega) (fun A G x => (many A G x).trans (Nat.le_succ _))
  have val := exact_hm (k:=6) (by decide) (by omega) om
  have shape : ShiftedMixed n 7 := by
    intro A G o sz
    change star n 7 + 1 ≤ A.card + (n-10).choose 6 at sz
    apply Game.single_outside (k:=6) G (by decide) (by omega) o _ sz
    by_contra! h
    exact (Nat.not_succ_le_self _) (sz.trans (many A G h))
  apply restricted_of (by decide) (by omega) _ (mixed_types (by decide)
    (by omega) (by omega) val shape)
  rw [expected,if_neg (by omega),if_neg (by omega)]
  exact val

theorem hm_seven (hn : 44 ≤ n) : Restricted n 7 := by
  refine seven_restricted (by omega) (paired_seven n (by omega)) ?_
  exact le_trans (b:=Nat.choose 33 5) (by decide +kernel) (Nat.choose_le_choose _ (by omega))

theorem hm_seven_from_35 (v : Claim 29 7 909784) (hn : 35 ≤ n) : Restricted n 7 := by
  refine seven_restricted (by omega) (improved_paired_seven (d:=6804) v n (by omega)) ?_
  exact le_trans (b:=Nat.choose 24 5) (by decide +kernel) (Nat.choose_le_choose _ (by omega))

#print axioms paired_seven
#print axioms improved_paired_seven
#print axioms general_gap_seven
#print axioms seven_close
#print axioms seven_restricted
#print axioms hm_seven
#print axioms hm_seven_from_35
end Four.Next
