import Pesos

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

lemma Feasible.by_order (G : Feasible x r) (hp : p.Valid n r m)
    (hq : q.Valid n r m) (e : compareBox n p q = true) : sumX x p ≤ sumX x q := by
  apply sum_le_sum
  intro u _
  apply G.order _ _ (hp.size _) (hq.size _)
  intro t ht
  rw [hp.occ_eq u t ht,hq.occ_eq u t ht]
  cases t with
  | zero => exact le_rfl
  | succ t =>
    have h := compare_imp e t ht
    simp only [Cell.val]
    split <;> simp [h]

lemma Feasible.vanish (G : Feasible x r) (hp : p.Valid n r m)
    (e : isZero n p = true) : sumX x p = 0 := by
  let z : Draw := ⟨p,0⟩
  have H := fit_draw (A:=z) (B:=z) (C:=z) (D:=z) hp hp hp hp e
  change sumX x z.p = _
  rw [← scaleX]
  exact sum_eq_zero fun u _ => G.zero (hp.size _) (H u)

lemma Feasible.two (G : Feasible x r) {t : ℕ} (ha : a.p.Valid n r m) (hb : b.p.Valid n r m)
    (e : test2 n t a b = true) : sumX x a.p + sumX x b.p ≤ 2^n := by
  rw [← scaleX x a,← scaleX x b,← sum_add_distrib]
  calc
    _ ≤ ∑ _ ∈ allBits n, (1:ℝ) := by
      apply sum_le_sum
      intro u _
      apply G.pair (ha.size _) (hb.size _)
      unfold test2 at e
      split at e
      · exact Or.inl (fit_draw ha hb hb hb e u)
      split at e
      · exact Or.inr (Or.inl (fit_draw ha ha hb hb e u))
      · exact Or.inr (Or.inr (fit_draw ha ha ha hb e u))
    _ = _ := by rw [bits_sum,one_mul]

lemma Feasible.three (G : Feasible x r) (ha : a.p.Valid n r m) (hb : b.p.Valid n r m)
    (hc : c.p.Valid n r m) (e : fit n 1 a a b c = true) :
    sumX x a.p + sumX x b.p + sumX x c.p ≤ 2 * 2^n := by
  rw [← scaleX x a,← scaleX x b,← scaleX x c,← sum_add_distrib,← sum_add_distrib]
  apply le_trans _ (bits_sum n 2).le
  exact sum_le_sum fun u _ => G.trio (ha.size _) (hb.size _) (hc.size _) (fit_draw ha ha hb hc e u)

lemma Feasible.quad (G : Feasible x r) (ha : a.p.Valid n r m) (hb : b.p.Valid n r m)
    (hc : c.p.Valid n r m) (hd : d.p.Valid n r m) (e : fit n 1 a b c d = true) :
    sumX x a.p + sumX x b.p + sumX x c.p + sumX x d.p ≤ 3 * 2^n := by
  rw [← scaleX x a,← scaleX x b,← scaleX x c,← scaleX x d,← sum_add_distrib,
      ← sum_add_distrib,← sum_add_distrib]
  apply le_trans _ (bits_sum n 3).le
  exact sum_le_sum fun u _ => G.four (ha.size _) (hb.size _) (hc.size _) (hd.size _)
    (fit_draw ha hb hc hd e u)

def value (x : Edge n → ℝ) : Sheet → ℝ
  | .one p l b => ((l:ℝ)-b) * sumX x p
  | .fork A B => value x A + value x B

lemma clean_zero (x : Edge n → ℝ) (h : S.clean = true) : value x S = 0 := by
  induction S with
  | one p l b =>
    simp only [Sheet.clean,Bool.and_eq_true,Nat.beq_eq] at h
    simp [value,h.1,h.2]
  | fork a b u v =>
    simp only [Sheet.clean,Bool.and_eq_true] at h
    simp [value,u h.1,v h.2]

lemma value_put (x : Edge n → ℝ) (S : Sheet) (i a b : ℕ) :
    value x (S.put i a b) = value x S + ((a:ℝ)-b)*sumX x (S.get i) := by
  induction S generalizing i with
  | one =>
    simp only [Sheet.put,value,Sheet.get,Nat.cast_add]
    ring
  | fork A B u v =>
    rw [Sheet.put,Sheet.get]
    split <;> simp only [value,u,v] <;> ring

structure Bound (x : Edge n → ℝ) (r m : ℕ) (s : State) : Prop where
  valid : s.t.valid n r m = true
  upper : value x s.t ≤ (s.y:ℝ) * 2^n

lemma start (x : Edge n → ℝ) {s : State} (h : beforeRun n r m s = true) :
    Bound x r m s := by
  simp only [beforeRun,Bool.and_eq_true,Nat.beq_eq] at h
  exact ⟨h.2,by rw [clean_zero x h.1.1,h.1.2];simp⟩

end LP

end Four
