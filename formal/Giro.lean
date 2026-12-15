import Tablero

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

lemma partners_in_layer (z : Z ∈ throughLayer i r) :
    (univ \ Z).powersetCard r = (interiorLayer i r).filter (fun A => Disjoint A Z) := by
  ext A
  rw [mem_powersetCard,mem_filter,mem_core]
  constructor
  · rintro ⟨u,s⟩
    have d : Disjoint A Z := disjoint_left.mpr fun _ h => (mem_sdiff.mp (u h)).2
    exact ⟨⟨s,fun v => disjoint_left.mp d v (mem_rim.mp z).2⟩,d⟩
  · rintro ⟨⟨s,_⟩,d⟩
    exact ⟨fun _ h => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp d h⟩,s⟩

lemma swap_links (i : Fin n) (r : ℕ) (g : Edge n → Edge n → ℝ) :
    (∑ Z ∈ throughLayer i r, ∑ A ∈ (univ \ Z).powersetCard r, g Z A) =
      ∑ A ∈ interiorLayer i r, ∑ Z ∈ (throughLayer i r).filter (fun Z => Disjoint A Z), g Z A := by
  calc
    _ = ∑ Z ∈ throughLayer i r, ∑ A ∈ interiorLayer i r,
        if Disjoint A Z then g Z A else 0 := by
      apply sum_congr rfl
      intro Z z
      rw [partners_in_layer z,sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro A _
      rw [sum_filter]

lemma flat_links (i : Fin n) (hr : 0 < r) (hn : 4*r = n) (f : Edge n → ℝ) :
    (∑ Z ∈ throughLayer i r, ∑ A ∈ (univ \ Z).powersetCard r, f A) =
      (partners r : ℝ) * ∑ A ∈ interiorLayer i r, f A := by
  rw [swap_links i r (fun _ A => f A),mul_sum]
  apply sum_congr rfl
  intro A a
  rw [sum_const,nsmul_eq_mul,partner_count hr hn a]

theorem fixed_cost (hr : 3 ≤ r) (hn : 4*r = n) (hi : i.val+1 = n) (G : PartitionTests x r) :
    (ballot (3*r-2) (r-2) : ℝ) * (∑ A ∈ interiorLayer i r, regularLoss x A) ≤
      ∑ Z ∈ throughLayer i r, ∑ A ∈ (univ \ Z).powersetCard r, freeRow x Z A := by
  rw [swap_links i r (freeRow x),mul_sum]
  apply sum_le_sum
  intro A a
  simp only [freeRow,← sum_filter,filter_filter,sum_const,nsmul_eq_mul]
  by_cases bad : band4 n ⊆ A
  · simp [regularLoss,bad]
  · exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast anchored_count hr hn hi a bad) (regular_pos G (mem_core.mp a).1)

#print axioms Four.LP.flat_links
#print axioms Four.LP.fixed_cost

end LP

end Four
