import CuatroMedias

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



namespace LP.Blocks

open scoped Classical
variable {x : Edge n → ℝ} {m : ℕ} {U A B C D Z : Edge n} {i j : Fin n}
variable {w h a b c d : List ℕ}

lemma separate (u : A ⊆ belt n m w) (v : B ⊆ belt n m w)
    (s : C ∈ tiles n w a) (t : D ∈ tiles n w b)
    (ab : Disjoint A B) (cd : Disjoint C D) : Disjoint (A ∪ C) (B ∪ D) := by
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨ab,belt_sep u (tile_bounds t).1⟩,⟨(belt_sep v (tile_bounds s).1).symm,cd⟩⟩

lemma product_avg (f g h v : Edge n → ℝ) (s : w.sum ≤ n)
    (join : accommodates w a b c d = true)
    (bound : ∀ A ∈ tiles n w a, ∀ B ∈ tiles n w b, ∀ C ∈ tiles n w c, ∀ D ∈ tiles n w d,
      Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D → v D ≤ f A + g B + h C) :
    avg (tiles n w d) v ≤ avg (tiles n w a) f + avg (tiles n w b) g + avg (tiles n w c) h := by
  induction w generalizing a b c d f g h v with
  | nil =>
    cases a with
    | cons => contradiction
    | nil =>
      cases b with
      | cons => contradiction
      | nil =>
        cases c with
        | cons => contradiction
        | nil =>
          cases d with
          | cons => contradiction
          | nil =>
            have q : ∅ ∈ tiles n [] [] := mem_singleton_self _
            simpa [tiles,avg] using bound _ q _ q _ q _ q (by simp) (by simp) (by simp)
              (by simp) (by simp) (by simp)
  | cons m w ih =>
    cases a with | nil => contradiction | cons p a =>
    cases b with | nil => contradiction | cons q b =>
    cases c with | nil => contradiction | cons k c =>
    cases d with | nil => contradiction | cons t d =>
    simp only [accommodates,Bool.and_eq_true,decide_eq_true_eq] at join
    rw [List.sum_cons] at s
    rw [avg_prod,avg_prod,avg_prod,avg_prod]
    have room := join.1
    rw [← belt_count s] at room
    apply belt_avg _ _ _ _ room
    intro A a' B b' C c' D d' ab ac ad bc bd cd
    apply ih _ _ _ _ (by omega) join.2
    intro H h' I i' J j' K k' hi hj hk ij ik jk
    obtain ⟨u,au⟩ := mem_powersetCard.mp a'
    obtain ⟨y,bu⟩ := mem_powersetCard.mp b'
    obtain ⟨z,cu⟩ := mem_powersetCard.mp c'
    obtain ⟨o,du⟩ := mem_powersetCard.mp d'
    exact bound _ (split_tiles.mpr ⟨A,H,u,au,h',rfl⟩) _ (split_tiles.mpr ⟨B,I,y,bu,i',rfl⟩)
      _ (split_tiles.mpr ⟨C,J,z,cu,j',rfl⟩) _ (split_tiles.mpr ⟨D,K,o,du,k',rfl⟩)
      (separate u y h' i' ab hi) (separate u z h' j' ac hj) (separate u o h' k' ad hk)
      (separate y z i' j' bc ij) (separate y o i' k' bd ik) (separate z o j' k' cd jk)

lemma test_avg (G : PartitionTests x r) (s : w.sum ≤ n) (u : a.sum = r)
    (v : b.sum = r) (y : c.sum = r) (z : d.sum = r) (join : accommodates w a b c d = true) :
    avg (tiles n w d) x ≤ avg (tiles n w a) (insideLoss x) + avg (tiles n w b) (insideLoss x) +
      avg (tiles n w c) (insideLoss x) := by
  apply product_avg _ _ _ _ s join
  intro A a' B b' C c' D d' ab ac ad bc bd cd
  have h := slack_pos G ((tile_bounds a').2.trans u) ((tile_bounds b').2.trans v)
    ((tile_bounds c').2.trans y) ((tile_bounds d').2.trans z) ab ac ad bc bd cd (Equiv.refl _)
  simp [slack] at h
  unfold insideLoss
  linarith only [h]

#print axioms Four.LP.Blocks.product_avg
#print axioms Four.LP.Blocks.test_avg

end LP.Blocks

end Four
