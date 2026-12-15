import Libro

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}

inductive Row where
  | ord (h i j : ℕ)
  | two (h t i j : ℕ)
  | three (h i j k : ℕ)
  | four (h i j k l b c d : ℕ)

def negFlag (n : ℕ) := 64^n - 1
def toDraw (T : Sheet) (i x : ℕ) : Draw := ⟨T.get i,x⟩

def Row.check (n : ℕ) (T : Sheet) : Row → Bool
  | .ord _ i j => compareBox n (T.get i) (T.get j)
  | .two _ t i j => test2 n t (toDraw T i 0) (toDraw T j (negFlag n))
  | .three _ i j k => fit n 1 (toDraw T i 0) (toDraw T i 0)
      (toDraw T j (negFlag n)) (toDraw T k ((T.get i).hi - (T.get i).lo))
  | .four _ i j k l b c d =>
    fit n 1 (toDraw T i 0) (toDraw T j b) (toDraw T k c) (toDraw T l d)

structure State where
  t : Sheet
  y : ℕ

def Row.post (A : State) : Row → State
  | .ord h i j => ⟨(A.t.put i h 0).put j 0 h, A.y⟩
  | .two h _ i j => ⟨(A.t.put i h 0).put j h 0, A.y+h⟩
  | .three h i j k => ⟨((A.t.put i h 0).put j h 0).put k h 0, A.y+2*h⟩
  | .four h i j k l _ _ _ =>
    ⟨(((A.t.put i h 0).put j h 0).put k h 0).put l h 0, A.y+3*h⟩

variable {F : Family n} {m : ℕ} {a b : State}

structure Bounded (F : Family n) (r m : ℕ) (a : State) : Prop where
  valid : a.t.valid n r m = true
  upper : a.t.value F ≤ (a.y:ℤ) * 2^n

theorem advance (G : Game F r) (ha : Bounded F r m a) (R : Row)
    (test : R.check n a.t = true) : Bounded F r m (R.post a) := by
  have v := ha.valid
  have base := ha.upper
  have ok (i f : ℕ) : (toDraw a.t i f).p.Valid n r m := Sheet.get_valid v i
  constructor
  · cases R <;> simp only [Row.post,Sheet.valid_put,v]
  cases R with
  | ord h i j =>
    have H := G.by_order (Sheet.get_valid v i) (Sheet.get_valid v j) test
    have H' := Nat.mul_le_mul_left h H
    have E : (h:ℤ)*score F (a.t.get i) ≤ (h:ℤ)*score F (a.t.get j) := by exact_mod_cast H'
    simp only [Row.post,Sheet.value_put,Sheet.get_put,Nat.cast_zero]
    linarith only [base,E]
  | two h t i j =>
    have H := G.two (t:=t) (ok i 0) (ok j (negFlag n)) test
    have E : (h:ℤ)*(score F (a.t.get i)+(score F (a.t.get j):ℤ)) ≤ (h:ℤ)*2^n := by
      exact_mod_cast Nat.mul_le_mul_left h H
    simp only [Row.post,Sheet.value_put,Sheet.get_put,Nat.cast_zero,Nat.cast_add]
    linarith only [base,E]
  | three h i j k =>
    have H := G.three (ok i 0) (ok j (negFlag n)) (ok k ((a.t.get i).hi - (a.t.get i).lo)) test
    have E : (h:ℤ)*(score F (a.t.get i)+score F (a.t.get j)+(score F (a.t.get k):ℤ)) ≤
        (h:ℤ)*(2*2^n) := by exact_mod_cast Nat.mul_le_mul_left h H
    simp only [Row.post,Sheet.value_put,Sheet.get_put,Nat.cast_zero,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat]
    linarith only [base,E]
  | four h i j k l b c d =>
    have H := G.four (ok i 0) (ok j b) (ok k c) (ok l d) test
    have E : (h:ℤ)*(score F (a.t.get i)+score F (a.t.get j)+score F (a.t.get k)+
        (score F (a.t.get l):ℤ)) ≤ (h:ℤ)*(3*2^n) := by exact_mod_cast Nat.mul_le_mul_left h H
    simp only [Row.post,Sheet.value_put,Sheet.get_put,Nat.cast_zero,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat]
    linarith only [base,E]

def runRows (n : ℕ) : List Row → State → Option State
  | [],a => some a
  | h::t,a => if h.check n a.t then runRows n t (h.post a) else none

theorem runRows_sound (G : Game F r) (ha : Bounded F r m a) (rows : List Row)
    (eq : runRows n rows a = some b) : Bounded F r m b := by
  induction rows generalizing a with
  | nil => simp only [runRows,Option.some.injEq] at eq; exact eq ▸ ha
  | cons h t ih =>
    rw [runRows] at eq
    split at eq
    · next ev => exact ih (advance G ha h ev) eq
    · contradiction

def beforeRun (n r m : ℕ) (a : State) : Bool :=
  a.t.clean && Nat.beq a.y 0 && a.t.valid n r m

def afterRun (n r m D bound : ℕ) (a : State) : Bool :=
  a.t.sorted n m && Nat.beq (a.t.size n) (n.choose r) &&
    Nat.ble (a.y + a.t.allowance n D) (D * bound)

lemma beginProof (F : Family n) (h : beforeRun n r m a = true) : Bounded F r m a := by
  simp only [beforeRun,Bool.and_eq_true,Nat.beq_eq] at h
  exact ⟨h.2,by rw [Sheet.clean_zero F h.1.1,h.1.2];simp⟩

theorem finalBound {D bound : ℕ} (G : Game F r) (hb : Bounded F r m b)
    (pos : 0 < D) (h : afterRun n r m D bound b = true) : F.card ≤ bound := by
  simp only [afterRun,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  have Pay := Sheet.pay G hb.valid D
  rw [Sheet.total G hb.valid h.1.1 h.1.2,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at Pay
  have eq : ((b.y:ℤ)+b.t.allowance n D)*2^n ≤ ((D:ℤ)*bound)*2^n := by
    exact_mod_cast (Nat.mul_le_mul_right (2^n) h.2)
  have th : (D:ℤ)*2^n*F.card ≤ (D:ℤ)*2^n*bound := by
    linarith only [Pay,eq,hb.upper]
  have z : (0:ℤ) < (D:ℤ)*2^n := by positivity
  exact_mod_cast le_of_mul_le_mul_left th z

def cert (n r m D bound : ℕ) (a : State) (rows : List Row) : Bool :=
  beforeRun n r m a && match runRows n rows a with
    | none => false
    | some b => afterRun n r m D bound b

def Claim (n r bound : ℕ) : Prop :=
  ∀ F : Family n, (∀ e ∈ F, e.card = r) → ¬ HasMatching F 4 → F.card ≤ bound

theorem close {bound : ℕ} (pos : 0 < r)
    (th : ∀ F : Family n, Game F r → F.card ≤ bound) : Claim n r bound := by
  intro F hno hfree
  obtain ⟨A,hc,hu,hm,hs⟩ := exists_leftShifted_matchingFree F hno hfree
  rw [← hc]
  exact th A ⟨pos,hs,hu,hm⟩

theorem cert_sound {D bound : ℕ} {rows : List Row}
    (pos : 0 < r) (hd : 0 < D) (c : cert n r m D bound a rows = true) : Claim n r bound := by
  rw [cert,Bool.and_eq_true] at c
  apply close pos
  intro F G
  have ha := beginProof F c.1
  have e := c.2
  split at e
  · contradiction
  · next b he => exact finalBound G (runRows_sound G ha rows he) hd e

end Four
