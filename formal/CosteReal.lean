import Masa
import Dualidad

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

lemma budget (G : Feasible x r) (V : p.Valid n r m) (l b D : ℕ) :
    (D:ℝ) * wt n p * sumX x p ≤ ((l:ℝ)-b) * sumX x p +
       (↑(if Nat.beq (D*wt n p + b - l) 0 then 0 else
        if isZero n p then 0 else D * wt n p + b - l) : ℝ) * 2^n := by
  obtain ⟨pos,upper⟩ := sumX_range G V
  by_cases z : isZero n p = true
  · rw [G.vanish V z,mul_zero,mul_zero,zero_add]
    positivity
  let c := D*wt n p + b - l
  have e : (if Nat.beq (D*wt n p + b - l) 0 then 0 else
      if isZero n p then 0 else D*wt n p + b - l) = c := by
    rw [if_neg z]
    split
    · next q => exact (Nat.beq_eq.mp q).symm
    · rfl
  rw [e]
  have h : (D:ℝ)*wt n p + b ≤ l + (c:ℝ) := by
    exact_mod_cast (show D*wt n p + b ≤ l+c by unfold c;omega)
  linarith only [mul_le_mul_of_nonneg_right h pos,mul_le_mul_of_nonneg_left upper
      (show (0:ℝ) ≤ c by positivity)]

lemma pay (G : Feasible x r) (V : S.valid n r m = true) (hn : 3 ≤ n) :
    99500000 * mass x S + 1000000 * mass (exterior x) S ≤
      value x S + (S.adjusted n:ℝ) * 2^n := by
  induction S with
  | one p l b =>
    have vp : p.Valid n r m := V
    have q := budget G vp l b (Sheet.reward p)
    have h := mul_le_mul_of_nonneg_left (reward_pay G vp hn)
      (show (0:ℝ) ≤ wt n p by positivity)
    simp only [mass,value,Sheet.adjusted]
    linarith only [q,h]
  | fork a b u v =>
    simp only [Sheet.valid,Bool.and_eq_true] at V
    simp only [mass,value,Sheet.adjusted,Nat.cast_add,mul_add,add_mul]
    linarith only [u V.1,v V.2]

noncomputable def size (x : Edge n → ℝ) (r : ℕ) := ∑ A ∈ layer n r, x A

def StableReal (n r : ℕ) := ∀ x : Edge n → ℝ, Feasible x r →
    199 * size x r + 2 * size (exterior x) r ≤ 199 * (star n r:ℝ)

theorem final {s : State} (hn : 3 ≤ n)
    (G : Feasible x r) (hs : Bound x r m s) (h : tight n r m s = true) :
    199 * size x r + 2 * size (exterior x) r ≤ 199 * (star n r:ℝ) := by
  simp only [tight,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  have P := pay G hs.valid hn
  rw [total _ hs.valid h.1.1 h.1.2,total _ hs.valid h.1.1 h.1.2] at P
  have cost : (s.y:ℝ)+s.t.adjusted n ≤ 99500000 * (star n r:ℝ) := by exact_mod_cast h.2
  have pos : 0 < (2:ℝ)^n := by positivity
  apply le_of_mul_le_mul_left _ pos
  unfold size
  linarith only [P,mul_le_mul_of_nonneg_right cost pos.le,hs.upper]

theorem compact {a : State} {rows : List Row} (hn : 3 ≤ n)
    (test : compactMargin n r m a rows = true) : StableReal n r := by
  rw [compactMargin,Bool.and_eq_true] at test
  intro F G
  have ha := start F test.1
  have e := test.2
  split at e
  · contradiction
  · next b he => exact final hn G (runRows_sound G ha rows he) e

#print axioms Four.LP.final

end LP

end Four
