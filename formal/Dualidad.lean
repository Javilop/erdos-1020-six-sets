import FilasReales

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open Packed
variable {a b : State}
theorem advance (G : Feasible x r) (ha : Bound x r m a) (R : Row)
    (test : R.check n a.t = true) : Bound x r m (R.post a) := by
  have v := ha.valid
  have base := ha.upper
  have ok (i f : ℕ) : (toDraw a.t i f).p.Valid n r m := Sheet.get_valid v i
  constructor
  · cases R <;> simp only [Row.post,Sheet.valid_put,v]
  cases R with
  | ord h i j =>
    have H := G.by_order (Sheet.get_valid v i) (Sheet.get_valid v j) test
    have E : (h:ℝ)*sumX x (a.t.get i) ≤ (h:ℝ)*sumX x (a.t.get j) := mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)
    simp only [Row.post,value_put,Sheet.get_put,Nat.cast_zero]
    linarith only [base,E]
  | two h t i j =>
    have H := G.two (t:=t) (ok i 0) (ok j (negFlag n)) test
    have E : (h:ℝ)*(sumX x (a.t.get i)+(sumX x (a.t.get j):ℝ)) ≤ (h:ℝ)*2^n := by
        exact mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)
    simp only [Row.post,value_put,Sheet.get_put,Nat.cast_zero,Nat.cast_add]
    linarith only [base,E]
  | three h i j k =>
    have H := G.three (ok i 0) (ok j (negFlag n)) (ok k ((a.t.get i).hi - (a.t.get i).lo)) test
    have E : (h:ℝ)*(sumX x (a.t.get i)+sumX x (a.t.get j)+(sumX x (a.t.get k):ℝ)) ≤
        (h:ℝ)*(2*2^n) := by
        exact mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)
    simp only [Row.post,value_put,Sheet.get_put,Nat.cast_zero,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat]
    linarith only [base,E]
  | four h i j k l b c d =>
    have H := G.quad (ok i 0) (ok j b) (ok k c) (ok l d) test
    have E : (h:ℝ)*(sumX x (a.t.get i)+sumX x (a.t.get j)+sumX x (a.t.get k)+
        (sumX x (a.t.get l):ℝ)) ≤ (h:ℝ)*(3*2^n) := by
        exact mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)
    simp only [Row.post,value_put,Sheet.get_put,Nat.cast_zero,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat]
    linarith only [base,E]

theorem runRows_sound (G : Feasible x r) (ha : Bound x r m a) (rows : List Row)
    (eq : runRows n rows a = some b) : Bound x r m b := by
  induction rows generalizing a with
  | nil => simp only [runRows,Option.some.injEq] at eq; exact eq ▸ ha
  | cons h t ih =>
    rw [runRows] at eq
    split at eq
    · next ev => exact ih (advance G ha h ev) eq
    · contradiction

theorem quickAdvance (hn : n ≤ 31) (hr : r ≤ 7) (G : Feasible x r) (ha : Bound x r m a) (R : Row)
    (test : R.quick n a.t = true) : Bound x r m (R.post a) := by
  have v := ha.valid
  have base := ha.upper
  have ok (i f : ℕ) : (toDraw a.t i f).p.Valid n r m := Sheet.get_valid v i
  constructor
  · cases R <;> simp only [Row.post,Sheet.valid_put,v]
  cases R with
  | ord h i j =>
    have H := G.by_order (Sheet.get_valid v i) (Sheet.get_valid v j)
      (orderSound hr (Sheet.get_valid v i) (Sheet.get_valid v j) test)
    have E : (h:ℝ)*sumX x (a.t.get i) ≤ (h:ℝ)*sumX x (a.t.get j) := mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)
    simp only [Row.post,value_put,Sheet.get_put,Nat.cast_zero]
    linarith only [base,E]
  | two h t i j =>
    have H := G.two (t:=t) (a:=orient (toDraw a.t i 0)) (b:=orient (toDraw a.t j (negFlag n)))
      (ok i 0) (ok j (negFlag n))
      (turbo2Sound (t:=t) hn hr (ok i 0) (ok j (negFlag n)) test)
    have E : (h:ℝ)*(sumX x (a.t.get i)+(sumX x (a.t.get j):ℝ)) ≤ (h:ℝ)*2^n := by
        exact mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)
    simp only [Row.post,value_put,Sheet.get_put,Nat.cast_zero,Nat.cast_add]
    linarith only [base,E]
  | three h i j k =>
    have H := G.three (a:=orient (toDraw a.t i 0)) (b:=orient (toDraw a.t j (negFlag n))) (c:=orient (toDraw a.t k ((a.t.get i).hi - (a.t.get i).lo)))
      (ok i 0) (ok j (negFlag n)) (ok k ((a.t.get i).hi - (a.t.get i).lo))
      (turboSound hn hr (ok i 0) (ok i 0) (ok j (negFlag n)) (ok k ((a.t.get i).hi - (a.t.get i).lo)) test)
    have E : (h:ℝ)*(sumX x (a.t.get i)+sumX x (a.t.get j)+(sumX x (a.t.get k):ℝ)) ≤
        (h:ℝ)*(2*2^n) := by
        exact mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)
    simp only [Row.post,value_put,Sheet.get_put,Nat.cast_zero,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat]
    linarith only [base,E]
  | four h i j k l b c d =>
    have H := G.quad (a:=orient (toDraw a.t i 0)) (b:=orient (toDraw a.t j b)) (c:=orient (toDraw a.t k c)) (d:=orient (toDraw a.t l d))
      (ok i 0) (ok j b) (ok k c) (ok l d)
      (turboSound hn hr (ok i 0) (ok j b) (ok k c) (ok l d) test)
    have E : (h:ℝ)*(sumX x (a.t.get i)+sumX x (a.t.get j)+sumX x (a.t.get k)+
        (sumX x (a.t.get l):ℝ)) ≤ (h:ℝ)*(3*2^n) := by
        exact mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)
    simp only [Row.post,value_put,Sheet.get_put,Nat.cast_zero,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat]
    linarith only [base,E]

theorem runQuick_sound (hn : n ≤ 31) (hr : r ≤ 7) (G : Feasible x r) (ha : Bound x r m a) (rows : List Row)
    (eq : runQuick n rows a = some b) : Bound x r m b := by
  induction rows generalizing a with
  | nil => simp only [runQuick,Option.some.injEq] at eq; exact eq ▸ ha
  | cons h t ih =>
    rw [runQuick] at eq
    split at eq
    · next ev => exact ih (quickAdvance hn hr G ha h ev) eq
    · contradiction


#print axioms runQuick_sound
#print axioms runRows_sound

end LP

end Four
