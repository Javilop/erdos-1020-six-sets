import Maximo

/-!
The three definitions collected here are copied from Google DeepMind,
Formal Conjectures, revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Copyright 2026 The Formal Conjectures Authors. License Apache 2.0
(see LICENCIA-Formal-Conjectures.txt). This local excerpt contains
only the definitions from the two files below. The proofs are new.
No proof of the open general conjecture is imported.
-/

-- FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean
namespace Finset
variable {V : Type*} [DecidableEq V]
def HasHypergraphMatching (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ M ⊆ H, M.card = k ∧ (M : Set (Finset V)).Pairwise Disjoint
end Finset

namespace Hypergraph
open scoped Classical in
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card
end Hypergraph

-- FormalConjectures/ErdosProblems/1020.lean
namespace Erdos1020
noncomputable def f (n r k : ℕ) : ℕ :=
  Hypergraph.extremalNumber n r fun H ↦ ¬ H.HasHypergraphMatching k
end Erdos1020

namespace Four
open Finset

lemma use_sup {n r b : ℕ} (h : Sharp n r b) (P : Family n → Prop)
    (equiv : ∀ H, P H ↔ ¬ HasMatching H 4) :
    Hypergraph.extremalNumber n r P = b := by
  classical
  unfold Hypergraph.extremalNumber
  apply le_antisymm
  · apply Finset.sup_le
    intro F hF
    obtain ⟨sub,free⟩ := mem_filter.mp hF
    exact h.1 F (fun a ha => (mem_powersetCard.mp ((mem_powerset.mp sub) ha)).2) ((equiv F).mp free)
  · obtain ⟨F,u,free,sz⟩ := h.2
    rw [← sz]
    apply Finset.le_sup (f := Finset.card)
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun a ha =>
      mem_powersetCard.mpr ⟨subset_univ _,u a ha⟩),(equiv F).mpr free⟩

lemma as_in_FC {n r b : ℕ} (h : Sharp n r b) : Erdos1020.f n r 4 = b :=
  use_sup h _ (fun _ => Iff.rfl)

lemma erdos_forms {r n : ℕ} (hr : 0 < r) (hn : r*4-1 ≤ n) (h : Sharp n r (erdos n r)) :
    Erdos1020.f n r 4 = max ((r*4-1).choose r) (n.choose r - (n-4+1).choose r) := by
  rw [as_in_FC h]
  unfold erdos
  split
  · next lt =>
    have en : r*4-1 = n := by omega
    rw [en,max_eq_left (Nat.sub_le _ _)]
  · rw [Nat.mul_comm 4 r,show n-4+1 = n-3 by omega]

/-- Exactly the r = 5, k = 4 instance of the Formal Conjectures statement. -/
theorem erdos_1020_5_4 (n : ℕ) (hn : 5 * 4 - 1 ≤ n) :
    Erdos1020.f n 5 4 =
      max ((5 * 4 - 1 : ℕ).choose 5) (n.choose 5 - (n - 4 + 1).choose 5) :=
  erdos_forms (by decide) hn (erdos5 n)

theorem lts_odd_five (n : ℕ) (_lo : 4 * 5 < n) (_hi : 2 * n < 11 * 5 + 1) :
    Erdos1020.f n 5 4 ≤ max ((4 * 5 - 1 : ℕ).choose 5) (n.choose 5 - (n-3).choose 5) := by
  simpa only [show n - 4 + 1 = n - 3 by omega] using (erdos_1020_5_4 n (by omega)).le

#print axioms erdos_1020_5_4
#print axioms lts_odd_five
end Four
