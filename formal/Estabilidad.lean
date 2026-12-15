import Pico
import Recorte
import MaxHM
import Cierre

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {m b d p : ℕ}

lemma ratio_first (hb : 3 ≤ b) (m : ℕ) :
    ∀ n ≥ b, star n 1 + 0 ≤ 22 * (n-m).choose 0 := by
  intro n hn
  simp [star]
  omega

lemma ratio_next (hm : m ≤ b) (hb : 3 ≤ b)
    (base : star b (k+2) + d ≤ 22 * (b-m).choose (k+1))
    (previous : ∀ n ≥ b, star n (k+1) + 0 ≤ 22 * (n-m).choose k) :
    ∀ n ≥ b, star n (k+2) + d ≤ 22 * (n-m).choose (k+1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n le ih =>
    rw [star_pascal (by omega),show n+1-m=n-m+1 by omega,Nat.choose_succ_succ]
    have := previous n le
    change star n (k+2) + star n (k+1) + d ≤
      22 * ((n-m).choose k + (n-m).choose (k+1))
    omega

/-- A coarse 44 is already enough above the transition. -/
theorem later (hn : 3 ≤ n) (le : 44*d ≤ k)
    (h : ∀ F : Family n, Legal F r → LargeCover F → 22 * F.card ≤ 21 * star n r) :
    Near n r k d := by
  intro F L
  by_cases large : LargeCover F
  · have a := h F L large
    have lf : F.card ≤ star n r := by omega
    let C := segment n 3
    have c : C.card = 3 := segment_count hn
    refine ⟨C,c,?_⟩
    have upper : distance F (meetFamily C r) ≤ 44*(star n r - F.card) := by
      have u := card_le_card (sdiff_subset (s:=F) (t:=meetFamily C r))
      have v := distance_id F (meetFamily C r)
      rw [meet_count c] at v
      omega
    have e : d * distance F (meetFamily C r) ≤ k * (star n r - F.card) := by
      apply (Nat.mul_le_mul_left d upper).trans
      rw [← mul_assoc,mul_comm d]
      exact Nat.mul_le_mul_right _ le
    rw [Nat.mul_sub_left_distrib] at e
    have := Nat.mul_le_mul_left k lf
    omega
  obtain ⟨C,c,cov⟩ := (large_iff hn).mp large
  exact ⟨C,c,covered_cost L (by omega) c cov⟩

lemma after_hm (hn : 3 ≤ n) (le : 44*d ≤ k)
    (val : NontrivialValue n r (hmBound n r))
    (bound : star n r + 22 ≤ 22 * (n-(r+3)).choose (r-1)) :
    Near n r k d := by
  apply later hn le
  intro F L H
  have v := val.1 F L H
  unfold hmBound at v
  omega

lemma after_seven (hn : 3 ≤ n) (le : 44*d ≤ k)
    (val : NontrivialValue n r b)
    (bound : 22*b ≤ 21*star n r) : Near n r k d := by
  apply later hn le
  exact fun F L H => (Nat.mul_le_mul_left _ (val.1 F L H)).trans bound

lemma stable_all (hr : 3 ≤ r) (hr' : r ≤ 6) (hn : 4*r+1 ≤ n) : Stable n r := by
  interval_cases r
  · exact stable3 _ hn
  · exact stable4 _ hn
  · exact stable5 _ hn
  · exact stable6 _ hn

/-- Both assertions of the preliminary stability proposition.
    The second one does not assume shiftedness. -/
theorem preliminary (hr : 3 ≤ r) (hr' : r ≤ 6) (hn : 4*r+1 ≤ n)
    (F : Family n) (L : Legal F r) :
    (IsLeftShifted F → distance F (meetFamily (segment n 3) r) + 200*F.card ≤ 200*star n r) ∧
    (LargeCover F → 2 * (n-r-3).choose (r-1) + 201*F.card ≤ 201*star n r) := by
  have S := stable_all hr hr' hn
  refine ⟨fun sh => dist_bound (by omega) S ⟨by omega,sh,L.unif,L.free⟩,?_⟩
  intro H
  obtain ⟨G,sz,hg,ne⟩ := shifted_nontrivial (by omega) (by omega) L H
  have a := S G hg
  cases r with
  | zero => omega
  | succ k =>
    have b := hg.outside_cost (by omega) ne
    rw [Nat.succ_sub_one]
    omega

#print axioms later
#print axioms preliminary

end Four
