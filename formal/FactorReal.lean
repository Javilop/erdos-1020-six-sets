import Distancias
import Mathlib.Data.Real.Basic

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



/-- The factor in the displayed formula of Theorem 2, as a real number. -/
noncomputable def factor (r : ℕ) : ℝ :=
  1 + 2 * ((4*r-4).choose r:ℝ) / (delta r:ℝ)

lemma factored (H : BestDistance r) : (den r:ℝ) * factor r = (num r:ℝ) := by
  obtain ⟨_,pos,e,_⟩ := H
  have eq : (num r:ℝ) * (delta r:ℝ) = (den r:ℝ) *
      ((delta r:ℝ) + 2 * ((4*r-4).choose r:ℝ)) := by exact_mod_cast e
  have nz : (delta r:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast pos)
  have f : factor r * (delta r:ℝ) =
      (delta r:ℝ) + 2 * ((4*r-4).choose r:ℝ) := by
    rw [factor,add_mul,one_mul,div_mul_cancel₀ _ nz]
  apply mul_right_cancel₀ nz
  rw [mul_assoc,f,eq]

def Works (r : ℕ) (K : ℝ) : Prop :=
  ∀ n ≥ 4*r+1, ∀ F : Finset (Finset (Fin n)),
    (∀ a ∈ F, a.card = r) → ¬ F.HasHypergraphMatching 4 →
      ∃ C : Finset (Fin n), C.card = 3 ∧
        (distance F (meetFamily C r) : ℝ) ≤
          K * ((star n r:ℝ) - (F.card:ℝ))

theorem works_exact (hr : 3 ≤ r) (hu : r ≤ 6) (H : BestDistance r) (K : ℝ) :
    Works r K ↔ factor r ≤ K := by
  have d : 0 < (den r:ℝ) := by exact_mod_cast H.1
  have eq := factored H
  constructor
  · intro h
    obtain ⟨F,L,pos,lo⟩ := H.2.2.2.2.1
    obtain ⟨C,c,le⟩ := h _ le_rfl F L.unif L.free
    have low : (num r:ℝ) * (star (4*r+1) r:ℝ) ≤
        (den r:ℝ) * (distance F (meetFamily C r):ℝ) + (num r:ℝ) * (F.card:ℝ) := by
      exact_mod_cast lo C c
    have gl : 0 < (star (4*r+1) r:ℝ) - (F.card:ℝ) :=
      sub_pos.mpr (by exact_mod_cast pos)
    apply le_of_mul_le_mul_right _ gl
    apply le_trans _ le
    apply le_of_mul_le_mul_left _ d
    rw [← mul_assoc,eq]
    linarith only [low]
  · intro h n hn F u free
    obtain ⟨C,c,le⟩ := H.2.2.2.1 n hn F ⟨u,free⟩
    have q : (den r:ℝ) * (distance F (meetFamily C r):ℝ) +
        (num r:ℝ) * (F.card:ℝ) ≤ (num r:ℝ) * (star n r:ℝ) := by exact_mod_cast le
    have room := level_all hr hu hn F u free
    have pos : 0 ≤ (star n r:ℝ) - (F.card:ℝ) := sub_nonneg.mpr (by exact_mod_cast room)
    refine ⟨C,c,le_trans ?_ (mul_le_mul_of_nonneg_right h pos)⟩
    apply le_of_mul_le_mul_left _ d
    rw [← mul_assoc,eq]
    linarith only [q]

#print axioms factored
#print axioms works_exact


/-- The witnessed minimum attains the upper bound. -/
def Attains (F : Family n) (r : ℕ) : Prop :=
  ∃ C : Edge n, C.card = 3 ∧
  (∀ T : Edge n, T.card = 3 → distance F (meetFamily C r) ≤ distance F (meetFamily T r)) ∧
  (distance F (meetFamily C r):ℝ) = factor r * ((star n r:ℝ) - (F.card:ℝ))

theorem attains_exact (hr : 3 ≤ r) (hu : r ≤ 6) (hn : 4*r+1 ≤ n) (H : BestDistance r)
    {F : Family n} (L : Legal F r) : Attains F r ↔ EqualityAt F r := by
  have room := level_all hr hu hn F L.unif L.free
  have d : 0 < (den r:ℝ) := by exact_mod_cast H.1
  have eq (C : Edge n) :
      ((distance F (meetFamily C r):ℝ) = factor r * ((star n r:ℝ) - (F.card:ℝ))) ↔
      (den r * distance F (meetFamily C r) = num r * (star n r - F.card)) := by
    rw [← mul_right_inj' (ne_of_gt d),← mul_assoc,factored H,← Nat.cast_sub room]
    norm_cast
  unfold Attains EqualityAt
  simp_rw [eq]

#print axioms attains_exact

end Four
