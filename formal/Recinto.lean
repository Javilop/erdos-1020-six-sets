import Escalon

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



/-- Small deficit forces support strictly smaller than the ground set. -/
def Within (n r b : ℕ) : Prop :=
  ∀ F : Family n, Game F r → (outs F).Nonempty →
    F ⊆ clique n r ∨ F.card ≤ b

lemma within_result {b c : ℕ} (hr : 2 ≤ r) (hn : 4*r-1 ≤ n) (en : r+3 ≤ n)
    (eq : (4*r-1).choose r = c) (lt : b < c) (H : Within n r b) :
    NontrivialValue n r c ∧
     ∀ F : Family n, Game F r → (outs F).Nonempty → F.card = c → F = clique n r := by
  have K := clique_ok hr hn
  have S := (clique_size hn).trans eq
  constructor
  · refine ⟨?_,clique n r,K.1,K.2,S⟩
    intro F L C
    obtain ⟨J,cj,G,O⟩ := shifted_nontrivial en (by omega) L C
    rcases H J G O with inc|low
    · exact cj.trans ((card_le_card inc).trans S.le)
    · exact cj.trans (low.trans lt.le)
  · intro F G O size
    exact eq_of_subset_of_card_le ((H F G O).resolve_right (by omega))
      (S.le.trans size.ge)

#print axioms within_result
end Four
