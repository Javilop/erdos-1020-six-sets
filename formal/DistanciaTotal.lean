import MargenParticion

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

lemma split_layer (i : Fin n) (r : ℕ) (g : Edge n → ℝ) :
    (∑ A ∈ layer n r, g A) =
      (∑ A ∈ interiorLayer i r, g A) + ∑ Z ∈ throughLayer i r, g Z := by
  have eq : layer n r = interiorLayer i r ∪ throughLayer i r := by
    ext A
    rw [mem_union,mem_core,mem_rim]
    simp only [layer,mem_powersetCard,subset_univ,true_and]
    tauto
  have d : Disjoint (interiorLayer i r) (throughLayer i r) :=
    disjoint_left.mpr fun _ a z => (mem_core.mp a).2 (mem_rim.mp z).2
  rw [eq,sum_union d]

lemma dist_start (G : PartitionTests x r) (hi : i.val+1 = n) :
    (∑ A ∈ layer n r, |x A - initial (n-1) A|) = holes x i r + escaped x i r ∧
    ((n-1).choose r:ℝ) - size x r = holes x i r - escaped x i r := by
  have eq : ∀ A : Edge n, A ⊆ segment n (n-1) ↔ i ∉ A := by
    intro A
    constructor
    · intro sub h
      have := segment_mem.mp (sub h)
      omega
    · intro no j hj
      have ne : j.val ≠ i.val := fun e => no ((Fin.ext e : j = i) ▸ hj)
      exact segment_mem.mpr (by omega)
  constructor
  · rw [split_layer i]
    congr 1
    · apply sum_congr rfl
      intro A a
      obtain ⟨s,u⟩ := mem_core.mp a
      rw [initial,if_pos ((eq _).mpr u),abs_of_nonpos (sub_nonpos.mpr (G.range _ s).2),
        neg_sub,insideLoss]
    · apply sum_congr rfl
      intro A a
      obtain ⟨s,u⟩ := mem_rim.mp a
      rw [initial,if_neg (fun h => (eq _).mp h u),sub_zero,abs_of_nonneg (G.range _ s).1]
  · have c : ∑ _ ∈ interiorLayer i r, (1:ℝ) = ((n-1).choose r:ℝ) := by
      simp [interiorLayer,card_erase_of_mem]
    unfold size holes escaped insideLoss
    rw [split_layer i,sum_sub_distrib,c]
    ring

/-- At the partition size the unique optimum has its own uniform bound. -/
theorem tests_stability (hr : 3 ≤ r) (hu : r ≤ 6) (hn : 4*r = n) (G : PartitionTests x r) :
    (∑ A ∈ layer n r, |x A - initial (n-1) A|) ≤
      91 * (((n-1).choose r:ℝ) - size x r) := by
  let i : Fin n := ⟨n-1,by omega⟩
  have w : i.val+1 = n := by simp [i];omega
  obtain ⟨h,q⟩ := dist_start G w
  rw [h,q]
  linarith only [charged hr hu hn w G]


theorem partition_stability (hr : 3 ≤ r) (hu : r ≤ 6) (hn : 4*r = n) (G : Local x r) :
    (∑ A ∈ layer n r, |x A - initial (n-1) A|) ≤
      91 * (((n-1).choose r:ℝ) - size x r) :=
  tests_stability hr hu hn G.toTests

#print axioms Four.LP.tests_stability

/-- Every ground-set size, including n = 4r. -/
theorem global_stability (hr : 3 ≤ r) (hu : r ≤ 6) (G : Local x r) :
    (∑ A ∈ layer n r, |x A - winner n r A|) ≤
      200 * ((Erdos1020.f n r 4:ℝ) - size x r) := by
  rw [(ordinary hr hu n).2]
  unfold winner target
  by_cases lt : n < 4*r
  · rw [if_pos lt,if_pos lt]
    have z : (∑ A ∈ layer n r, |x A - initial n A|) = (n.choose r:ℝ) - size x r := by
      rw [← initial_size (le_rfl : n ≤ n) r]
      unfold size
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro A a
      have u : A ⊆ segment n n := fun i _ => segment_mem.mpr i.isLt
      rw [initial,if_pos u,abs_of_nonpos (sub_nonpos.mpr (G.range _ (mem_powersetCard.mp a).2).2),
        neg_sub]
    rw [z]
    linarith only [G.short.1]
  rw [if_neg lt,if_neg lt]
  by_cases eq : n = 4*r
  · rw [if_pos eq,if_pos eq,← eq]
    linarith only [partition_stability hr hu eq.symm G,G.partition_upper (by omega) eq.symm]
  rw [if_neg eq,if_neg eq]
  exact (fractional hr hu (by omega) x G).1

#print axioms Four.LP.partition_stability
#print axioms Four.LP.global_stability

end LP

end Four
