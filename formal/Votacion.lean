import DistanciaTotal

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

/-- The reflection-free form of the ballot identity, including the
    first impossible layer. -/
lemma ballot_line (m k : ℕ) (h : 4*(k+1) ≤ m+1) :
    ballot m (k+1) + 3*m.choose k = m.choose (k+1) := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [ballot]
    split
    · rename_i le
      have t := ih k le
      rw [Nat.choose_succ_succ]
      cases k with
      | zero =>
        simp only [Nat.choose_zero_right,Nat.succ_eq_add_one] at t ⊢
        have z : ballot m 0 = 1 := by cases m <;> rfl
        omega
      | succ k =>
        rw [Nat.choose_succ_succ]
        have := ih k (by omega)
        simp only [Nat.succ_eq_add_one]
        omega
    · rename_i v
      have e := Nat.choose_succ_right_eq (m+1) k
      rw [show m+1-k=3*(k+1) by omega] at e
      apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
      rw [e,zero_add,Nat.succ_eq_add_one]
      ac_rfl

lemma ballot_ratio (m k : ℕ) (h : 4*k ≤ m) :
    (m-k+1)*ballot m k = (m-4*k+1)*m.choose k := by
  cases k with
  | zero =>
    have z : ballot m 0 = 1 := by cases m <;> rfl
    simp [z]
  | succ k =>
    have e := ballot_line m k (by omega)
    have t := Nat.choose_succ_right_eq m k
    rw [show m-(k+1)+1 = m-k by omega]
    have w : m-k = (m-4*(k+1)+1) + 3*(k+1) := by omega
    have eq := congrArg (fun z : ℕ => z * (m-k)) e
    simp only [Nat.add_mul,mul_assoc,← t] at eq
    calc
      _ = ballot m (k+1) * (m-k) := Nat.mul_comm _ _
      _ = (m-4*(k+1)+1)*m.choose (k+1) := by
        apply Nat.add_right_cancel (m:=3*(m.choose (k+1)*(k+1)))
        rw [eq]
        conv => lhs; rhs; rw [w]
        ring

lemma ballot_whole (hn : 4*r = n) :
    (3*r+1)*ballot n r = n.choose r := by
  simpa only [show n-r = 3*r by omega,hn,Nat.sub_self,zero_add,one_mul] using
    ballot_ratio n r hn.le

lemma ballot_pair (hr : 0 < r) (hn : 4*r = n) :
    (n-2).choose r ≤ 6*r*ballot (n-3) (r-1) := by
  have t := ballot_ratio (n-3) (r-1) (by omega)
  rw [show n-3-4*(r-1)+1=2 by omega, show n-3-(r-1)+1=3*r-1 by omega] at t
  have u := Nat.add_one_mul_choose_eq (n-3) (r-1)
  rw [show n-3+1=n-2 by omega, Nat.sub_add_cancel hr] at u
  have z : (n-2).choose r ≤ 4*((n-3).choose (r-1)) := by
    apply Nat.le_of_mul_le_mul_right _ hr
    rw [← u]
    calc
      _ ≤ 4*r*((n-3).choose (r-1)) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ac_rfl
  apply z.trans
  rw [show 4 = 2*2 by rfl,mul_assoc,← t,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

#print axioms Four.LP.ballot_line
#print axioms Four.LP.ballot_whole
#print axioms Four.LP.ballot_pair

end LP

end Four
