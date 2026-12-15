import ViaRapida
import Sectores

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}

variable {m t h i z : ℕ} {a b : State} {F : Family n}

/-- A fixed profile has no varying coordinate. -/
def face (n z : ℕ) := (Cell.mk z z).points n ∅

theorem frozen (z : ℕ) (u : Bits) : (Cell.mk z z).points n u = face n z := by
  have H (i : ℕ) : (Cell.mk z z).val u i = (Cell.mk z z).val ∅ i := by
    cases i <;> simp [Cell.val]
  simp only [face,Cell.points,H]

theorem exactBit (F : Family n) (z : ℕ) :
    score F ⟨z,z⟩ = 2^n * bit F (face n z) := by
  unfold score
  simp only [frozen,sum_const,all_card]
  rfl

def award (a : State) (i h : ℕ) : State := ⟨a.t.put i 0 h, a.y-h⟩
def cancel (a : State) (i h : ℕ) : State := ⟨a.t.put i h 0, a.y⟩

theorem Bounded.present (ha : Bounded F r m a) (hm : face n z ∈ F)
    (hi : a.t.get i = ⟨z,z⟩) (hh : h ≤ a.y) : Bounded F r m (award a i h) := by
  constructor
  · simpa only [award,Sheet.valid_put] using ha.valid
  have h1 : score F ⟨z,z⟩ = 2^n := by simp [exactBit,bit,hm]
  simp only [award, Sheet.value_put, hi, h1, Int.natCast_sub hh, Nat.cast_zero,
    Nat.cast_pow, Nat.cast_ofNat]
  linarith only [ha.upper]

theorem Bounded.absent (ha : Bounded F r m a) (hm : face n z ∉ F)
    (hi : a.t.get i = ⟨z,z⟩) : Bounded F r m (cancel a i h) := by
  constructor
  · simpa only [cancel,Sheet.valid_put] using ha.valid
  have h1 : score F ⟨z,z⟩ = 0 := by simp [exactBit,bit,hm]
  simpa only [cancel, Sheet.value_put, hi, h1, Nat.cast_zero,mul_zero,add_zero] using ha.upper

def concluded (n r m D bound : ℕ) (a : State) : Bool :=
  a.t.sorted n m && Nat.beq (a.t.size n) (n.choose r) &&
    Nat.blt (a.y + a.t.allowance n D) (D * (bound+1))

theorem below {D bound : ℕ} (G : Game F r) (hb : Bounded F r m b)
    (pos : 0 < D) (h : concluded n r m D bound b = true) : F.card ≤ bound := by
  simp only [concluded,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at h
  have Pay := Sheet.pay G hb.valid D
  rw [Sheet.total G hb.valid h.1.1 h.1.2,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at Pay
  have eq : ((b.y:ℤ)+b.t.allowance n D)*2^n < ((D:ℤ)*(bound+1:ℕ))*2^n := by
    exact_mod_cast (Nat.mul_lt_mul_of_pos_right h.2 (by positivity : 0 < 2^n))
  have th : (D:ℤ)*2^n*F.card < (D:ℤ)*2^n*(bound+1:ℕ) := by
    linarith only [Pay,eq,hb.upper]
  have z : (0:ℤ) < (D:ℤ)*2^n := by positivity
  have t' : F.card < bound+1 := by exact_mod_cast lt_of_mul_lt_mul_left th z.le
  exact Nat.le_of_lt_succ t'

theorem lastReport {m D y b : ℕ} {s : Sheet} {i : Summary}
    (h : describe n m D s = i)
    (test : (i.ok && Nat.beq i.total (n.choose r) && Nat.blt (y+i.charge) (D*(b+1))) = true) :
    concluded n r m D b ⟨s,y⟩ = true := by
  subst i; exact test

#print axioms below
end Four
