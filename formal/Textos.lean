import Estabilidad
import Cuadro

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



def target (n r : ℕ) :=
  if n < 4*r then n.choose r else
  if n = 4*r then (4*r-1).choose r else star n r

def num (r : ℕ) := if r=3 then 113 else if r=4 then 502 else if r=5 then 2963 else 3953
def den (r : ℕ) := if r=3 then 1 else if r=4 then 7 else if r=5 then 51 else 77

def delta (r : ℕ) := star (4*r+1) r - (4*r-1).choose r

theorem level_all (hr : 3 ≤ r) (hr' : r ≤ 6) (hn : 4*r+1 ≤ n) :
    Claim n r (star n r) := by
  interval_cases r
  · exact level3 _ hn
  · exact level4 _ hn
  · exact level5 _ hn
  · exact level6 _ hn

/-- Theorem 1 in the three regimes of the paper. -/
theorem ordinary (hr : 3 ≤ r) (hr' : r ≤ 6) (n : ℕ) :
    Sharp n r (target n r) ∧ Erdos1020.f n r 4 = target n r := by
  suffices v : Sharp n r (target n r) from ⟨v,as_in_FC v⟩
  unfold target
  split
  · next h => exact small h
  split
  · next h => rw [← h];exact kleitman (by omega) h.symm
  exact ⟨level_all hr hr' (by omega),lowerStar (by omega) r⟩

theorem ordinary_equality (hr : 3 ≤ r) (hr' : r ≤ 6) (hn : 4*r+1 ≤ n)
    (F : Family n) (L : Legal F r) :
    F.card = star n r ↔ ∃ C : Edge n, C.card = 3 ∧ F = meetFamily C r :=
  only_stars (by omega) (by omega) (stable_all hr hr' hn) L.unif L.free

theorem ordinary_reference (hr : 3 ≤ r) (hr' : r ≤ 6) (hn : r*4-1 ≤ n) :
    Erdos1020.f n r 4 =
      max ((r*4-1).choose r) (n.choose r - (n-4+1).choose r) :=
  erdos_forms (by omega) hn
    (exact_formula (by omega) (fun _ bound => level_all hr hr' bound) n)

set_option maxHeartbeats 0 in
theorem constants (hr : 3 ≤ r) (hr' : r ≤ 6) :
    0 < den r ∧ 0 < delta r ∧
    num r * delta r = den r * (delta r + 2 * (4*r-4).choose r) := by
  interval_cases r <;> decide +kernel

/-- Any rational bound valid on this one ground set must be at least k/d. -/
theorem smallest {d u v : ℕ} (proof : Realized n r k d)
    (other : Near n r u v) : k*v ≤ u*d := by
  obtain ⟨F,L,lt,ref⟩ := proof
  obtain ⟨C,c,hi⟩ := other F L
  have lo := ref C c
  have q : 0 < star n r - F.card := by omega
  have a : k * (star n r - F.card) ≤ d * distance F (meetFamily C r) := by
    rw [Nat.mul_sub_left_distrib];omega
  have b : v * distance F (meetFamily C r) ≤ u * (star n r - F.card) := by
    rw [Nat.mul_sub_left_distrib];omega
  apply Nat.le_of_mul_le_mul_right _ q
  calc
    _ = v * (k * (star n r - F.card)) := by ac_rfl
    _ ≤ v * (d * distance F (meetFamily C r)) := Nat.mul_le_mul_left _ a
    _ = d * (v * distance F (meetFamily C r)) := by ac_rfl
    _ ≤ d * (u * (star n r - F.card)) := Nat.mul_le_mul_left _ b
    _ = _ := by ac_rfl

#print axioms ordinary
#print axioms ordinary_equality
#print axioms ordinary_reference
#print axioms constants
#print axioms smallest

end Four
