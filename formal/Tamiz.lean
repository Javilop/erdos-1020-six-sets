import Siete

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {F : Family n} {a : Edge n} {b z : ℕ}

lemma past_one {u t : ℕ} (ht : t ≤ n) (hu : occ a u ≤ 1) :
    occ a t ≤ 1+(t-u) := by
  by_cases below : t ≤ u
  · have sub : cut a t ⊆ cut a u := fun _ h =>
      mem_filter.mpr ⟨(mem_filter.mp h).1, ((mem_filter.mp h).2).trans_le below⟩
    exact (card_le_card sub).trans (hu.trans (by omega))
  · have h : u ≤ t := by omega
    clear below
    induction t, h using Nat.le_induction with
    | base => exact hu.trans (by omega)
    | succ t h ih =>
      have x := ih (by omega)
      rw [jumped (by omega)]
      split <;> omega

lemma Game.with_seven (G : Game F r)
    (mem : face n z ∈ F) (V : (frozenCell z).Valid n r 0)
    (test : ∀ i : Fin (n+1), min r (min i.val (1+(i.val-7))) +
      3 * (frozenCell z).val ∅ i.val ≤ i.val) :
    F ⊆ seven n r := by
  intro A h
  have u := G.uniform _ h
  apply in_seven.mpr
  refine ⟨u,?_⟩
  by_contra! low
  apply G.no4 h mem mem mem
  intro t ht
  have H := test ⟨t,Nat.lt_succ_iff.mpr ht⟩
  change min r (min t (1+(t-7))) + 3 * (frozenCell z).val ∅ t ≤ t at H
  have hc : occ (face n z) t = (frozenCell z).val ∅ t := V.occ_eq ∅ t ht
  have bound : occ A t ≤ min r (min t (1+(t-7))) :=
    le_min ((occ_cap A t).trans u.le) (le_min (occ_bound _ ht) (past_one ht (by omega)))
  rw [hc]
  omega

theorem seven_of_branches (hk : 1 ≤ k) (hn : 7 ≤ n) (big : 4*(k+1) ≤ n)
    (sz : sevenSize n (k+1) = b)
    (gap : star n (k+1) + 2 ≤ b + (n-(k+1)-3).choose k)
    (V : (frozenCell z).Valid n (k+1) 0)
    (test : ∀ i : Fin (n+1), min (k+1) (min i.val (1+(i.val-7))) +
      3 * (frozenCell z).val ∅ i.val ≤ i.val)
    (absent : ∀ F : Family n, Game F (k+1) → 2 ≤ (outs F).card →
       face n z ∉ F → F.card < b) :
    NontrivialValue n (k+1) b ∧
     ∀ F : Family n, Game F (k+1) → (outs F).Nonempty →
     F.card = b → F = seven n (k+1) := by
  have both := seven_ok (r:=k+1) (by omega) hn (by omega)
  have size := (seven_count (k:=k) hn).trans sz
  have cutdown (F : Family n) (G : Game F (k+1)) (ho : (outs F).Nonempty) :
      F ⊆ seven n (k+1) ∨ F.card < b := by
    by_cases has : face n z ∈ F
    · exact Or.inl (G.with_seven has V test)
    right
    by_cases many : 2 ≤ (outs F).card
    · exact absent F G many has
    have loss := G.outside_cost big ho
    omega
  constructor
  · refine ⟨?_,seven n (k+1),both.1,both.2,size⟩
    intro F L C
    obtain ⟨H,h,G,O⟩ := shifted_nontrivial (by omega) (by omega) L C
    rcases cutdown H G O with sub|low
    · exact h.trans ((card_le_card sub).trans size.le)
    · exact h.trans low.le
  · intro F G O eq
    exact eq_of_subset_of_card_le ((cutdown F G O).resolve_right (by omega))
      (size.le.trans eq.ge)

#print axioms seven_of_branches
end Four
