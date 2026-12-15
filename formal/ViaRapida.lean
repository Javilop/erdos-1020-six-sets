import Acelera

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}

open Packed
variable {F : Family n} {m : ℕ} {a b : State}

def Row.quick (n : ℕ) (T : Sheet) : Row → Bool
  | .ord _ i j => turboOrder n (T.get i) (T.get j)
  | .two _ t i j => turbo2 n t (toDraw T i 0) (toDraw T j (negFlag n))
  | .three _ i j k => turbo n (toDraw T i 0) (toDraw T i 0)
      (toDraw T j (negFlag n)) (toDraw T k ((T.get i).hi - (T.get i).lo))
  | .four _ i j k l b c d =>
    turbo n (toDraw T i 0) (toDraw T j b) (toDraw T k c) (toDraw T l d)

theorem quickAdvance (hn : n ≤ 31) (hr : r ≤ 7) (G : Game F r) (ha : Bounded F r m a) (R : Row)
    (test : R.quick n a.t = true) : Bounded F r m (R.post a) := by
  have v := ha.valid
  have base := ha.upper
  have ok (i f : ℕ) : (toDraw a.t i f).p.Valid n r m := Sheet.get_valid v i
  constructor
  · cases R <;> simp only [Row.post,Sheet.valid_put,v]
  cases R with
  | ord h i j =>
    have H := G.by_order (Sheet.get_valid v i) (Sheet.get_valid v j)
      (orderSound hr (Sheet.get_valid v i) (Sheet.get_valid v j) test)
    have H' := Nat.mul_le_mul_left h H
    have E : (h:ℤ)*score F (a.t.get i) ≤ (h:ℤ)*score F (a.t.get j) := by exact_mod_cast H'
    simp only [Row.post,Sheet.value_put,Sheet.get_put,Nat.cast_zero]
    linarith only [base,E]
  | two h t i j =>
    have H := G.two (t:=t) (a:=orient (toDraw a.t i 0)) (b:=orient (toDraw a.t j (negFlag n)))
      (ok i 0) (ok j (negFlag n))
      (turbo2Sound (t:=t) hn hr (ok i 0) (ok j (negFlag n)) test)
    have E : (h:ℤ)*(score F (a.t.get i)+(score F (a.t.get j):ℤ)) ≤ (h:ℤ)*2^n := by
      exact_mod_cast Nat.mul_le_mul_left h H
    simp only [Row.post,Sheet.value_put,Sheet.get_put,Nat.cast_zero,Nat.cast_add]
    linarith only [base,E]
  | three h i j k =>
    have H := G.three (a:=orient (toDraw a.t i 0)) (b:=orient (toDraw a.t j (negFlag n))) (c:=orient (toDraw a.t k ((a.t.get i).hi - (a.t.get i).lo)))
      (ok i 0) (ok j (negFlag n)) (ok k ((a.t.get i).hi - (a.t.get i).lo))
      (turboSound hn hr (ok i 0) (ok i 0) (ok j (negFlag n)) (ok k ((a.t.get i).hi - (a.t.get i).lo)) test)
    have E : (h:ℤ)*(score F (a.t.get i)+score F (a.t.get j)+(score F (a.t.get k):ℤ)) ≤
        (h:ℤ)*(2*2^n) := by exact_mod_cast Nat.mul_le_mul_left h H
    simp only [Row.post,Sheet.value_put,Sheet.get_put,Nat.cast_zero,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat]
    linarith only [base,E]
  | four h i j k l b c d =>
    have H := G.four (a:=orient (toDraw a.t i 0)) (b:=orient (toDraw a.t j b)) (c:=orient (toDraw a.t k c)) (d:=orient (toDraw a.t l d))
      (ok i 0) (ok j b) (ok k c) (ok l d)
      (turboSound hn hr (ok i 0) (ok j b) (ok k c) (ok l d) test)
    have E : (h:ℤ)*(score F (a.t.get i)+score F (a.t.get j)+score F (a.t.get k)+
        (score F (a.t.get l):ℤ)) ≤ (h:ℤ)*(3*2^n) := by exact_mod_cast Nat.mul_le_mul_left h H
    simp only [Row.post,Sheet.value_put,Sheet.get_put,Nat.cast_zero,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat]
    linarith only [base,E]

def runQuick (n : ℕ) : List Row → State → Option State
  | [],a => some a
  | h::t,a => if h.quick n a.t then runQuick n t (h.post a) else none

theorem runQuick_sound (hn : n ≤ 31) (hr : r ≤ 7) (G : Game F r) (ha : Bounded F r m a) (rows : List Row)
    (eq : runQuick n rows a = some b) : Bounded F r m b := by
  induction rows generalizing a with
  | nil => simp only [runQuick,Option.some.injEq] at eq; exact eq ▸ ha
  | cons h t ih =>
    rw [runQuick] at eq
    split at eq
    · next ev => exact ih (quickAdvance hn hr G ha h ev) eq
    · contradiction

end Four
