import Cierre

/-!
Numerical comparison with equation (2) of arXiv:1402.1505v4.
The earlier paper uses k for the size of one member, and ell for the
forbidden matching size. The main proof has no dependency on that paper.
-/
open Finset
namespace EarlierClaim

def stepCount (n k ell i : ℕ) : ℕ :=
  ∑ j ∈ (range (k+1)).filter (fun j => i ≤ j),
    Nat.choose (ell*i-1) j * Nat.choose (n-ell*i+1) (k-j)

def stepMaximum (n k ell : ℕ) : ℕ :=
  (Icc 1 k).sup (stepCount n k ell)

theorem comparison : stepMaximum 25 6 4 = 102487 := by decide +kernel

theorem earlier_implies (h : Erdos1020.f 25 6 4 = stepMaximum 25 6 4) :
    Erdos1020.f 25 6 4 = 102487 := h.trans comparison

theorem our_proof_implies : Erdos1020.f 25 6 4 = stepMaximum 25 6 4 :=
  Four.f25.trans comparison.symm

def pref (a : ℕ) (X : Finset ℕ) := (X.filter (· ≤ a)).card

def row (j : ℕ) : Finset ℕ := (range 6).image (fun i => j + 4*i)

/-- For a = 7 and psi = 1/7, all four disjoint rows have value at least psi. -/
theorem admits_all : (∀ j ∈ Icc 1 4, (row j).card = 6 ∧ 1 ≤ pref 7 (row j)) ∧
    (∀ i ∈ Icc 1 4, ∀ j ∈ Icc 1 4, i ≠ j → Disjoint (row i) (row j)) ∧
    (∀ j ∈ Icc 1 4, row j ⊆ Icc 1 25) := by decide +kernel

/-- Two sets from a particular shifted family defeat every one-prefix
    separation of row 4. This says nothing by itself about maximizers. -/
theorem two_members : ∀ a ∈ Icc 1 25,
    min (pref a {4,5,6,7,8,9}) (pref a {2,21,22,23,24,25}) ≤ pref a (row 4) := by
  decide +kernel

#print axioms comparison
#print axioms our_proof_implies
#print axioms admits_all
#print axioms two_members
end EarlierClaim
