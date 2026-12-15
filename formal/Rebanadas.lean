import Franjas

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



namespace LP.Blocks

open scoped Classical
variable {x : Edge n → ℝ} {m : ℕ} {U A B C D Z : Edge n} {i j : Fin n}
variable {w h a b c d : List ℕ}

lemma tile_forced (p : A ∈ tiles n w a) (g : forced w a = true) : quiet A := by
  induction w generalizing A a with
  | nil =>
    cases a with
    | nil =>
      rw [show A = ∅ from mem_singleton.mp p]
      exact quiet.empty
    | cons => contradiction
  | cons m w ih =>
    cases a with
    | nil => contradiction
    | cons k a =>
      simp only [forced,Bool.and_eq_true,decide_eq_true_eq] at g
      have cnt := (tile_bounds p).2
      rw [List.sum_cons] at cnt
      obtain ⟨B,C,u,_,c,rfl⟩ := split_tiles.mp p
      intro t ht
      by_cases good : t ≤ w.sum
      · have sub : cut (B ∪ C) t ⊆ cut C t := by
          intro j e
          obtain ⟨q,h⟩ := mem_filter.mp e
          exact mem_filter.mpr ⟨(mem_union.mp q).resolve_left (fun f =>
            (mem_sdiff.mp (u f)).2 (segment_mem.mpr (lt_of_lt_of_le h good))),h⟩
        exact (Nat.mul_le_mul_left 4 (card_le_card sub)).trans (ih c g.2 t ht)
      · have := occ_cap (B ∪ C) t
        omega

lemma belt_first (hi : i.val+1 = n) (s : 1+w.sum = n) :
    belt n 1 w = {i} := by
  apply eq_of_subset_of_card_le _ (by rw [card_singleton,belt_count s.le])
  intro j h
  obtain ⟨_,u⟩ := mem_sdiff.mp h
  have v : j.val ≥ w.sum := le_of_not_gt fun a => u (segment_mem.mpr a)
  exact mem_singleton.mpr (Fin.ext (by omega))

lemma zero_side (hi : i.val+1 = n) (s : 1+w.sum = n)
    (t : A ∈ tiles n (1::w) (0::a)) : i ∉ A := by
  obtain ⟨B,C,_,u,c,rfl⟩ := split_tiles.mp t
  rw [card_eq_zero.mp u,empty_union]
  intro f
  have := segment_mem.mp ((tile_bounds c).1 f)
  omega

lemma one_side (hi : i.val+1 = n) (s : 1+w.sum = n)
    (t : A ∈ tiles n (1::w) (1::a)) : i ∈ A := by
  obtain ⟨B,C,h,u,_,rfl⟩ := split_tiles.mp t
  rw [belt_first hi s] at h
  have z := eq_of_subset_of_card_le h (by rw [card_singleton,u])
  exact mem_union_left _ (z.symm ▸ mem_singleton_self _)

noncomputable def avg (F : Family n) (f : Edge n → ℝ) :=
  (F.card:ℝ)⁻¹ * ∑ A ∈ F, f A

lemma avg_zero (F : Family n) {f : Edge n → ℝ} (h : ∀ A ∈ F, f A = 0) : avg F f = 0 := by
  rw [avg,sum_eq_zero h,mul_zero]

lemma avg_eq (F : Family n) (f : Edge n → ℝ) (s : 0 < F.card) :
    (F.card:ℝ)*avg F f = ∑ A ∈ F, f A := by
  have u : (F.card:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast s)
  rw [avg,← mul_assoc,mul_inv_cancel₀ u,one_mul]

lemma avg_pos (F : Family n) {f : Edge n → ℝ} (h : ∀ A ∈ F, 0 ≤ f A) : 0 ≤ avg F f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg h)

lemma avg_prod (n m k : ℕ) (w a : List ℕ) (g : Edge n → ℝ) :
    avg (tiles n (m::w) (k::a)) g =
    avg ((belt n m w).powersetCard k) (fun B => avg (tiles n w a) (fun C => g (B ∪ C))) := by
  unfold avg
  rw [tiles,card_image_of_injOn (join_inj _ _ _ _ _),card_product,sum_image (join_inj _ _ _ _ _),
    sum_product,Nat.cast_mul,mul_inv_rev,← mul_sum]
  unfold joinParts
  ring

#print axioms Four.LP.Blocks.tile_forced
#print axioms Four.LP.Blocks.zero_side
#print axioms Four.LP.Blocks.one_side
#print axioms Four.LP.Blocks.avg_prod

end LP.Blocks

end Four
