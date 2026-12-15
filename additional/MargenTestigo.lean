import Inicio

open Finset Erdos1020Proof
namespace Four
variable {n r m i D bound : ℕ} {F : Family n} {a : State}

theorem top_points (p : Cell) :
    p.points n (range n) = face n p.hi := by
  have H (j : ℕ) (hj : j ≤ n) : p.val (range n) j = (Cell.mk p.hi p.hi).val ∅ j := by
    cases j with
    | zero => rfl
    | succ k => simp [Cell.val,mem_range,Nat.lt_of_succ_le hj]
  ext j
  simp only [face,Cell.points,mem_filter,H j.val j.isLt.le,H (j.val+1) j.isLt]

theorem top_score (p : Cell) (h : face n p.hi ∈ F) : 0 < score F p := by
  have hh : bit F (p.points n (range n)) = 1 := by simp [top_points,bit,h]
  have t := single_le_sum (f:=fun u => bit F (p.points n u)) (fun a _ => Nat.zero_le _)
    (show range n ∈ allBits n by simp)
  rw [hh] at t
  exact t

def witnessDebit (b : State) (j : ℕ) : State := ⟨b.t.put j 0 1,b.y⟩

/-- Charging one unit at a cell which is hit at least once gives strictness,
    without assuming that membership is constant on that cell. -/
theorem witnessStrict (G : Game F r) (ha : Bounded F r m a)
    (hit : face n (a.t.get i).hi ∈ F)
    (pos : 0 < D) (test : afterRun n r m D bound (witnessDebit a i) = true) :
    F.card < bound := by
  let b := witnessDebit a i
  have v : b.t.valid n r m = true := by
    simpa only [b,witnessDebit,Sheet.valid_put] using ha.valid
  have nz : 0 < (score F (a.t.get i):ℤ) := by exact_mod_cast top_score (a.t.get i) hit
  have ub : b.t.value F < (b.y:ℤ)*2^n := by
    simp only [b,witnessDebit,Sheet.value_put,Nat.cast_zero,Nat.cast_one]
    linarith only [ha.upper,nz]
  change afterRun n r m D bound b = true at test
  simp only [afterRun,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at test
  have Pay := Sheet.pay G v D
  rw [Sheet.total G v test.1.1 test.1.2,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at Pay
  have eq : ((b.y:ℤ)+b.t.allowance n D)*2^n ≤ ((D:ℤ)*bound)*2^n := by
    exact_mod_cast (Nat.mul_le_mul_right (2^n) test.2)
  have th : (D:ℤ)*2^n*F.card < (D:ℤ)*2^n*bound := by
    linarith only [Pay,eq,ub]
  exact_mod_cast lt_of_mul_lt_mul_left th (by positivity)

theorem exactReport {y : ℕ} {s : Sheet} {q : Summary}
    (h : describe n m D s = q)
    (test : (q.ok && Nat.beq q.total (n.choose r) && Nat.ble (y+q.charge) (D*bound)) = true) :
    afterRun n r m D bound ⟨s,y⟩ = true := by
  subst q; exact test

#print axioms witnessStrict
#print axioms exactReport
end Four
