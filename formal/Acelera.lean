import Carriles

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}

namespace Packed

variable {m i : ℕ} {a b c d : Draw} {p q : Cell}

lemma getFit {t : ℕ} (e : ∀ i < n,
    a.left i + b.left i + c.left i + d.left i ≤ t+i ∧
    a.right i + b.right i + c.right i + d.right i ≤ t+i) :
    fit n t a b c d = true := by
  induction n generalizing t a b c d with
  | zero => rfl
  | succ n ih =>
    simp only [fit,Bool.and_eq_true,Nat.ble_eq]
    constructor
    · have h := e 0 (Nat.zero_lt_succ n)
      simp only [Draw.left, Draw.right, Draw.first, Draw.second, Cell.base, Cell.top,
        dig, Nat.beq_eq, Nat.add_zero] at h ⊢
      exact h
    · apply ih
      intro i hi
      have h := e (i+1) (Nat.succ_lt_succ hi)
      rw [show t+(i+1) = t+1+i by omega] at h
      exact h

lemma getOrder (e : ∀ i < n, dig p.lo i ≤ dig q.lo i ∧ dig p.hi i ≤ dig q.hi i) :
    compareBox n p q = true := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    simp only [compareBox,Bool.and_eq_true,Nat.ble_eq]
    exact ⟨e 0 (Nat.zero_lt_succ _),ih fun i hi => e (i+1) (Nat.succ_lt_succ hi)⟩

def turboOrder (n : ℕ) (p q : Cell) :=
  leDigits n p.lo q.lo && leDigits n p.hi q.hi

lemma orderSound (hr : r ≤ 7) (Vp : p.Valid n r m) (Vq : q.Valid n r m)
    (test : turboOrder n p q = true) : compareBox n p q = true := by
  rw [turboOrder,Bool.and_eq_true] at test
  have cap : r ≤ 31 := by omega
  apply getOrder
  intro i hi
  exact ⟨leDigits_sound (fun j hj => ((small Vp hj).1.trans (small Vp hj).2.2).trans cap)
      (fun j hj => ((small Vq hj).1.trans (small Vq hj).2.2).trans cap) test.1 hi,
    leDigits_sound (fun j hj => (small Vp hj).2.2.trans cap)
      (fun j hj => (small Vq hj).2.2.trans cap) test.2 hi⟩

lemma sum4 {x y z v : ℕ} (ha : ∀ j<n, dig x j ≤ 7) (hb : ∀ j<n, dig y j ≤ 7)
    (hc : ∀ j<n, dig z j ≤ 7) (hd : ∀ j<n, dig v j ≤ 7) (hi : i < n) :
    dig (x+y+z+v) i = dig x i + dig y i + dig z i + dig v i ∧
    dig (x+y+z+v) i ≤ 31 := by
  have h2 (j) (hj : j<n) : dig (x+y) j = dig x j + dig y j := by
    exact dig_add (fun k hk => by have := ha k hk; have := hb k hk; omega) hj
  have h3 (j) (hj : j<n) : dig (x+y+z) j = dig x j + dig y j + dig z j := by
    rw [dig_add (n:=n) _ hj,h2 j hj]
    intro k hk
    rw [h2 k hk]
    have := ha k hk
    have := hb k hk
    have := hc k hk
    omega
  have bound (j) (hj : j<n) :
      dig x j + dig y j + dig z j + dig v j ≤ 31 := by
    specialize ha j hj
    specialize hb j hj
    specialize hc j hj
    specialize hd j hj
    omega
  rw [dig_add (n:=n) _ hi,h3 i hi]
  · exact ⟨rfl,bound i hi⟩
  intro j hj
  rw [h3 j hj]
  exact (bound j hj).trans_lt (by decide)

lemma run4 {x y z v : ℕ} (hn : n ≤ 31) (ha : ∀ j<n, dig x j ≤ 7)
    (hb : ∀ j<n, dig y j ≤ 7) (hc : ∀ j<n, dig z j ≤ 7)
    (hd : ∀ j<n, dig v j ≤ 7) (test : leDigits n (x+y+z+v) (deadlines n 1) = true)
    (hi : i < n) : dig x i + dig y i + dig z i + dig v i ≤ 1+i := by
  have A {i} (h : i < n) := sum4 ha hb hc hd h
  have h := leDigits_sound (fun j hj => (A hj).2)
    (fun j hj => by rw [dig_deadline (by omega) hj]; omega) test hi
  rwa [(A hi).1,dig_deadline (by omega) hi] at h

def turbo (n : ℕ) (a b c d : Draw) :=
  (Nat.ble a.p.lo a.p.hi && Nat.ble b.p.lo b.p.hi &&
   Nat.ble c.p.lo c.p.hi && Nat.ble d.p.lo d.p.hi) &&
  leDigits n (firstWord a+firstWord b+firstWord c+firstWord d) (deadlines n 1) &&
  leDigits n (secondWord a+secondWord b+secondWord c+secondWord d) (deadlines n 1)

lemma turboSound (hn : n ≤ 31) (hr : r ≤ 7)
    (va : a.p.Valid n r m) (vb : b.p.Valid n r m)
    (vc : c.p.Valid n r m) (vd : d.p.Valid n r m)
    (test : turbo n a b c d = true) :
    fit n 1 (orient a) (orient b) (orient c) (orient d) = true := by
  simp only [turbo,Bool.and_eq_true,Nat.ble_eq] at test
  obtain ⟨⟨⟨⟨⟨A,B⟩,C⟩,D⟩,L⟩,R⟩ := test
  have capLeft {x : Draw} (V : x.p.Valid n r m) (h : x.p.lo ≤ x.p.hi) (i) (hi : i<n) :
      dig (firstWord x) i ≤ 7 := (bounds_word V h hi).2.2.1.trans hr
  have capRight {x : Draw} (V : x.p.Valid n r m) (h : x.p.lo ≤ x.p.hi) (i) (hi : i<n) :
      dig (secondWord x) i ≤ 7 := (bounds_word V h hi).2.2.2.trans hr
  apply getFit
  intro i hi
  have X := bounds_word va A hi
  have Y := bounds_word vb B hi
  have Z := bounds_word vc C hi
  have W := bounds_word vd D hi
  rw [← X.1, ← Y.1, ← Z.1, ← W.1, ← X.2.1, ← Y.2.1, ← Z.2.1, ← W.2.1]
  exact ⟨run4 hn (capLeft va A) (capLeft vb B) (capLeft vc C) (capLeft vd D) L hi,
         run4 hn (capRight va A) (capRight vb B) (capRight vc C) (capRight vd D) R hi⟩

def turbo2 (n t : ℕ) (a b : Draw) : Bool :=
  if Nat.beq t 1 then turbo n a b b b else
  if Nat.beq t 2 then turbo n a a b b else turbo n a a a b

lemma turbo2Sound {t : ℕ} (hn : n ≤ 31) (hr : r ≤ 7)
    (va : a.p.Valid n r m) (vb : b.p.Valid n r m)
    (test : turbo2 n t a b = true) :
    test2 n t (orient a) (orient b) = true := by
  unfold turbo2 at test
  unfold test2
  split
  · next h => rw [if_pos h] at test; exact turboSound hn hr va vb vb vb test
  · next h =>
      rw [if_neg h] at test
      split
      · next h' => rw [if_pos h'] at test; exact turboSound hn hr va va vb vb test
      · next h' => rw [if_neg h'] at test; exact turboSound hn hr va va va vb test

end Packed
end Four
