import Intervalo

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



/-- Width of the top interval, measured below the restricted maximum. -/
def width (r : ℕ) := if r=3 then 0 else if r=4 then 2 else if r=5 then 18 else 147

def boundaryCap (r : ℕ) := (4*r-1).choose r - (width r + 1)

def Band (r : ℕ) := ∀ F : Family (4*r+1),
  (Legal F r ∧ LargeCover F ∧ boundaryCap r < F.card) ↔
    ∃! U : Edge (4*r+1), FewHoles U F r (width r)

def UniqueSharp (r : ℕ) := ∀ n ≥ 4*r+1, ∀ F : Family n, Legal F r →
    (Saturates F r (num r) (den r) ↔ n = 4*r+1 ∧ CompleteType F r)

set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem boundary_data (hr : 3 ≤ r) (hr' : r ≤ 6) :
    Tight r (width r) ∧ (4*r-1).choose r = boundaryCap r + 1 + width r ∧
    width r < (4*r-4).choose r ∧ width r < (4*r-2).choose (r-1) ∧
    44*den r < num r ∧ (4*r-1).choose r < star (4*r+1) r ∧
    2*den r*(4*r-4).choose r + (num r-den r)*(4*r-1).choose r =
      (num r-den r)*star (4*r+1) r ∧
    2*den r*boundaryCap r*(4*r+1-r).choose 3 + (num r-den r)*boundaryCap r*(4*r+1).choose 3 <
      (num r-den r)*star (4*r+1) r*(4*r+1).choose 3 := by
  constructor
  · interval_cases r <;> constructor <;> decide +kernel
  · interval_cases r <;> decide +kernel

theorem exact_edge (hr : 3 ≤ r) (hr' : r ≤ 6)
    (H : Within (4*r+1) r (boundaryCap r))
    (late : ∀ n ≥ 4*r+2, Near n r 44 1) :
    Band r ∧ UniqueSharp r := by
  obtain ⟨t,floor,thin,thin',gap,lt,eq,arith⟩ := boundary_data hr hr'
  constructor
  · intro F
    exact band_iff H t hr rfl floor thin thin'
  · intro n hn F L
    by_cases q : n = 4*r+1
    · subst n
      simp only [true_and,eq_self]
      exact rigidity H t (by omega) (by omega) (by omega) (by omega) floor.le lt eq arith L
    · exact iff_of_false
        (fun s => s.near_contra L (late n (by omega)) (by simpa using gap)) (fun e => q e.1)

#print axioms exact_edge

end Four
