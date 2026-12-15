import Ultimo

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}

set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem extremal13_of_cuts
    (H : ∀ F : Family 13, Game F 3 → face 13 14391974043031282384896 ∈ F →
       face 13 14391955452279266476032 ∉ F → F.card ≤ 164) :
    NontrivialValue 13 3 165 ∧
     ∀ F : Family 13, Game F 3 → (outs F).Nonempty →
     F.card = 165 → F = clique 13 3 := by
  have K (F : Family 13) (G : Game F 3) (ho : (outs F).Nonempty) :
      F ⊆ clique 13 3 ∨ F.card ≤ 164 := by
    by_cases h : face 13 14391955452279266476032 ∈ F
    · left
      exact G.with_last (m:=11) h (by rfl) (by decide +kernel)
    · right
      exact H F G (G.out0 ho (by rfl) (by decide +kernel)) h
  have Q : (clique 13 3).card = 165 :=
    (clique_size (by decide : 4*3-1 ≤ 13)).trans (by decide +kernel)
  constructor
  · have c : NontrivialValue 13 3 ((4*3-1 : ℕ).choose 3) := by
      apply clique_exact (by decide) (by decide) (by decide)
      intro F G ho
      rcases K F G ho with inc|lt
      · exact (card_le_card inc).trans (clique_size (by decide)).le
      · exact lt.trans (by decide +kernel)
    rwa [show (4*3-1 : ℕ).choose 3 = 165 by decide +kernel] at c
  · intro F G ho eq
    rcases K F G ho with inc|lt
    · exact eq_of_subset_of_card_le inc (Q.le.trans eq.ge)
    · omega

#print axioms extremal13_of_cuts
end Four
