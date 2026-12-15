import ViaRapida
import BasesMargen
import Mathlib.Data.Real.Basic

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



namespace LP
variable {x : Edge n → ℝ} {a b c d : Edge n} {m : ℕ}

def Fits (a b c d : Edge n) : Prop :=
  ∀ t ≤ n, occ a t + occ b t + occ c t + occ d t ≤ t

/-- Monotonicity and the forbidden-list inequalities, without integrality.
    The braces on the last line denote a finite set. Repetitions affect
    feasibility of the list, but a repeated entry is charged only once. -/
structure Feasible (x : Edge n → ℝ) (r : ℕ) : Prop where
  range : ∀ a, a.card = r → 0 ≤ x a ∧ x a ≤ 1
  order : ∀ a b, a.card = r → b.card = r → (∀ t ≤ n, occ a t ≤ occ b t) → x a ≤ x b
  avoid : ∀ a b c d, a.card = r → b.card = r → c.card = r → d.card = r →
    Fits a b c d → 1 ≤ ∑ e ∈ ({a,b,c,d} : Family n), (1-x e)

lemma loss_add (x : Edge n → ℝ) (a : Edge n) (F : Family n) (ha : x a ≤ 1) :
    ∑ e ∈ insert a F, (1-x e) ≤ 1 - x a + ∑ e ∈ F, (1-x e) := by
  by_cases f : a ∈ F
  · rw [insert_eq_of_mem f]
    linarith
  · exact (sum_insert f).le

lemma Feasible.zero (G : Feasible x r) (ha : a.card = r) (e : Fits a a a a) :
    x a = 0 := by
  have t := G.avoid a a a a ha ha ha ha e
  simp only [insert_eq_of_mem (mem_singleton_self a),sum_singleton] at t
  linarith [(G.range a ha).1]

lemma Feasible.pair (G : Feasible x r) (ha : a.card = r) (hb : b.card = r)
    (e : Fits a b b b ∨ Fits a a b b ∨ Fits a a a b) : x a + x b ≤ 1 := by
  have q : 1 ≤ ∑ u ∈ ({a,b} : Family n), (1-x u) := by
    rcases e with h|h|h
    · simpa only [insert_eq_of_mem (mem_singleton_self b)] using G.avoid _ _ _ _ ha hb hb hb h
    · simpa only [insert_eq_of_mem (mem_singleton_self b),insert_idem]
        using G.avoid _ _ _ _ ha ha hb hb h
    · simpa only [insert_idem] using G.avoid _ _ _ _ ha ha ha hb h
  have le := q.trans (loss_add _ _ _ (G.range a ha).2)
  rw [sum_singleton] at le
  linarith

lemma Feasible.trio (G : Feasible x r) (ha : a.card = r) (hb : b.card = r)
    (hc : c.card = r) (e : Fits a a b c) : x a + x b + x c ≤ 2 := by
  have t := G.avoid _ _ _ _ ha ha hb hc e
  rw [insert_idem] at t
  have l := t.trans (loss_add _ _ _ (G.range a ha).2)
  have f := loss_add x b {c} (G.range b hb).2
  rw [sum_singleton] at f
  linarith

lemma Feasible.four (G : Feasible x r) (ha : a.card = r) (hb : b.card = r)
    (hc : c.card = r) (hd : d.card = r) (e : Fits a b c d) :
    x a + x b + x c + x d ≤ 3 := by
  have t := G.avoid _ _ _ _ ha hb hc hd e
  have l := t.trans (loss_add _ _ _ (G.range a ha).2)
  have f := loss_add x b {c,d} (G.range b hb).2
  have g := loss_add x c {d} (G.range c hc).2
  rw [sum_singleton] at g
  linarith

lemma fit_draw {A B C D : Draw} (ha : A.p.Valid n r m) (hb : B.p.Valid n r m)
    (hc : C.p.Valid n r m) (hd : D.p.Valid n r m)
    (e : fit n 1 A B C D = true) (u : Bits) :
    Fits (A.take n u) (B.take n u) (C.take n u) (D.take n u) := by
  intro t ht
  cases t with
  | zero => simp [occ,cut]
  | succ i =>
    have H := fit_imp e i ht
    rw [Draw.at_step ha u ht, Draw.at_step hb u ht, Draw.at_step hc u ht,Draw.at_step hd u ht]
    rw [show 1+i = i+1 by omega] at H
    split
    · exact H.2
    · exact H.1

def sumX (x : Edge n → ℝ) (p : Cell) := ∑ u ∈ allBits n, x (p.points n u)

lemma scaleX (x : Edge n → ℝ) (a : Draw) :
    (∑ u ∈ allBits n, x (a.take n u)) = sumX x a.p := by
  have sub : a.mark n ⊆ range n := filter_subset _ _
  have closed (u : Bits) (h : u ∈ allBits n) : symmDiff u (a.mark n) ∈ allBits n := by
    refine mem_powerset.mpr fun i hi => ?_
    rcases mem_symmDiff.mp hi with q|q
    · exact (mem_powerset.mp h) q.1
    · exact sub q.1
  refine sum_bij' (fun u _ => symmDiff u (a.mark n)) (fun u _ => symmDiff u (a.mark n))
    closed closed (fun u _ => swap_twice _ _) (fun u _ => swap_twice _ _) (fun u _ => rfl)

lemma bits_sum (n : ℕ) (u : ℝ) : ∑ _ ∈ allBits n, u = u * 2^n := by
  rw [sum_const,all_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]

lemma sumX_range (G : Feasible x r) {p : Cell} (hp : p.Valid n r m) :
    0 ≤ sumX x p ∧ sumX x p ≤ 2^n := by
  constructor
  · exact sum_nonneg fun u _ => (G.range _ (hp.size u)).1
  · apply (sum_le_sum (s:=allBits n) (g:=fun _ => (1:ℝ)) (fun u _ =>
        (G.range _ (hp.size u)).2)).trans
    rw [bits_sum,one_mul]

end LP

end Four
