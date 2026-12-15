import Textos
import TeoremaHM

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



/-- In a layer, uniformity is required, the inclusion count is zero-indexed,
    and we require at most three pairwise disjoint members. -/
def Restricted (n r : ℕ) : Prop :=
  NontrivialValue n r (expected n r) ∧
  ∀ F : Family n, (Legal F r ∧ LargeCover F ∧ F.card = expected n r) ↔ Models F r

/-- Sharp upper bound for every n and a matching obstruction on 4r+1
    points. Comparison uses cross multiplication of rational constants. -/
def BestDistance (r : ℕ) : Prop :=
  0 < den r ∧ 0 < delta r ∧
  num r * delta r = den r * (delta r + 2 * (4*r-4).choose r) ∧
  (∀ n ≥ 4*r+1, Near n r (num r) (den r)) ∧
  Realized (4*r+1) r (num r) (den r) ∧
  ∀ u v : ℕ, 0 < v → (∀ n ≥ 4*r+1, Near n r u v) → num r * v ≤ u * den r

lemma restricted_of (hr : 3 ≤ r) (hn : 4*r ≤ n)
    (val : NontrivialValue n r (expected n r)) (cl : Classification n r) :
    Restricted n r := by
  refine ⟨val,fun F => ⟨?_,admissible_model hr hn⟩⟩
  rintro ⟨L,C,q⟩
  exact (cl F L C).mp q

lemma optimal_of (hr : 3 ≤ r) (hr' : r ≤ 6)
    (upper : ∀ n ≥ 4*r+1, Near n r (num r) (den r))
    (lower : Realized (4*r+1) r (num r) (den r)) :
    BestDistance r := by
  obtain ⟨d,h,c⟩ := constants hr hr'
  exact ⟨d,h,c,upper,lower,fun _ _ _ a => smallest lower (a _ le_rfl)⟩

/-- In the deficit notation of the manuscript. -/
lemma deficit_form {d : ℕ} (hr : 3 ≤ r) (hr' : r ≤ 6) (hn : 4*r+1 ≤ n)
    (h : Near n r k d) (F : Family n) (L : Legal F r) :
    ∃ C : Edge n, C.card = 3 ∧ d * distance F (meetFamily C r) ≤ k * (star n r - F.card) := by
  obtain ⟨C,c,q⟩ := h F L
  have sm := Nat.mul_le_mul_left k (level_all hr hr' hn _ L.unif L.free)
  exact ⟨C,c,by rw [Nat.mul_sub_left_distrib];omega⟩

#print axioms restricted_of
#print axioms optimal_of
#print axioms deficit_form

end Four
