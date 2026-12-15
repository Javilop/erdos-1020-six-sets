import FilasReales
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

def layer (n r : ℕ) := (univ : Edge n).powersetCard r

noncomputable def exterior (x : Edge n → ℝ) (A : Edge n) : ℝ := if occ A 3 = 0 then x A else 0

noncomputable def mass (x : Edge n → ℝ) : Sheet → ℝ
  | .one p _ _ => wt n p * sumX x p
  | .fork a b => mass x a + mass x b

lemma sumX_singletons (x : Edge n → ℝ) (hp : p.Valid n r m) :
    sumX x p = ∑ A ∈ layer n r, x A * (score {A} p : ℝ) := by
  simp only [score,Nat.cast_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  have mem : p.points n u ∈ layer n r := mem_powersetCard.mpr ⟨subset_univ _,hp.size _⟩
  simp [bit,mem,mul_ite]

lemma linear (x : Edge n → ℝ) (h : S.valid n r m = true) :
    mass x S = ∑ A ∈ layer n r, x A * (S.mass {A} : ℝ) := by
  induction S with
  | one p l b =>
    rw [mass,sumX_singletons x (show p.Valid n r m from h),mul_sum]
    apply sum_congr rfl
    intro A _
    simp only [Sheet.mass,Nat.cast_mul]
    ring
  | fork a b u v =>
    simp only [Sheet.valid,Bool.and_eq_true] at h
    simp only [mass,u h.1,v h.2,Sheet.mass,Nat.cast_add,mul_add,sum_add_distrib]

lemma total (x : Edge n → ℝ) (V : S.valid n r m = true) (ord : S.sorted n m = true)
    (sz : S.size n = n.choose r) :
    mass x S = (2:ℝ)^n * ∑ A ∈ layer n r, x A := by
  rw [linear x V,mul_sum]
  apply sum_congr rfl
  intro A h
  have unif : ∀ a ∈ ({A} : Family n), a.card = r := by
    intro a ha
    rw [mem_singleton.mp ha]
    exact (mem_powersetCard.mp h).2
  rw [Sheet.normalTotal unif V ord sz,card_singleton,mul_one,Nat.cast_pow,Nat.cast_ofNat,mul_comm]

lemma reward_pay (G : Feasible x r) (V : p.Valid n r m) (hn : 3 ≤ n) :
    99500000 * sumX x p + 1000000 * sumX (exterior x) p ≤ Sheet.reward p * sumX x p := by
  unfold Sheet.reward
  split
  · have le : sumX (exterior x) p ≤ sumX x p := by
      apply sum_le_sum
      intro u _
      unfold exterior
      split
      · exact le_rfl
      · exact (G.range _ (V.size _)).1
    push_cast
    linarith
  · next h =>
    have nz : p.low 3 ≠ 0 := by
      change dig p.lo 2 ≠ 0
      simpa [Nat.beq_eq] using h
    have z : sumX (exterior x) p = 0 := by
      apply sum_eq_zero
      intro u _
      unfold exterior
      apply if_neg
      intro eq
      have hle := (V.bounds u 3 hn).1
      rw [V.occ_eq u 3 hn] at eq
      omega
    rw [z]
    push_cast
    ring_nf
    exact le_rfl

#print axioms total

end LP

end Four
