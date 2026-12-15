import TestigoDoce
import Partir2
import Partir3
import Partir4
import Partir5
import Partir6
import Salida7

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

/-- The box, the partition tests and the zero conditions on admissible
    fourfold lists alone. No monotonicity of the weights is required. -/
def WorksOnPartitions (r : ℕ) (K : ℝ) : Prop :=
  ∀ x : Edge (4*r) → ℝ, PartitionTests x r →
    (∑ A ∈ layer (4*r) r, |x A - initial (4*r-1) A|) ≤
      K*(((4*r-1).choose r:ℝ)-size x r)

noncomputable def sharpPart (r : ℕ) : ℝ := if r = 3 then 187 / 37 else 2*(r:ℝ)-1

lemma unit_case (G : PartitionTests x 1) (hn : 4 = n) (hi : i.val+1 = n) :
    escaped x i 1 = 0 := by
  apply sum_eq_zero
  intro Z z
  obtain ⟨s,u⟩ := mem_rim.mp z
  have eq : Z = {i} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr u)
    (by rw [s,card_singleton])).symm
  apply G.zero _ s
  intro t ht
  by_cases early : t ≤ i.val
  · have h : ¬ i.val < t := by omega
    have e : cut Z t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨jz,w⟩ := mem_filter.mp hj
      rw [eq,mem_singleton] at jz
      subst j
      exact h w
    simp [occ,e]
  · have := occ_cap Z t
    omega

theorem upper_partition (hr : 0 < r) (hu : r ≤ 7) : WorksOnPartitions r (sharpPart r) := by
  intro x G
  let i : Fin (4*r) := ⟨4*r-1, by omega⟩
  have hi : i.val+1 = 4*r := by simp [i];omega
  obtain ⟨l,m⟩ := dist_start G hi
  rw [l,m]
  interval_cases r
  · have h := unit_case G (by decide) hi
    norm_num [sharpPart,h]
  · have h := Blocks.Partition2.upper G hi
    norm_num [sharpPart]
    linarith only [h]
  · have h := Blocks.Partition3.upper G hi
    norm_num [sharpPart]
    linarith only [h]
  · have h := Blocks.Partition4.upper G hi
    norm_num [sharpPart]
    linarith only [h]
  · have h := Blocks.Partition5.upper G hi
    norm_num [sharpPart]
    linarith only [h]
  · have h := Blocks.Partition6.upper G hi
    norm_num [sharpPart]
    linarith only [h]
  · have h := Blocks.Partition7.upper G hi
    norm_num [sharpPart]
    linarith only [h]

theorem attain_partition (hr : 0 < r) :
    ∃ x : Edge (4*r) → ℝ, PartitionTests x r ∧ 0 < ((4*r-1).choose r:ℝ)-size x r ∧
      (∑ A ∈ layer (4*r) r, |x A - initial (4*r-1) A|) =
        sharpPart r * (((4*r-1).choose r:ℝ)-size x r) := by
  by_cases e : r = 3
  · subst r
    exact ⟨Twelve.model,Twelve.feasible,Twelve.witness⟩
  · let j : Fin (4*r) := ⟨4*r-2, by omega⟩
    have hj : j.val+2 = 4*r := by simp [j];omega
    refine ⟨nearClique j,near_valid (by rfl) _,?_⟩
    rw [sharpPart,if_neg e]
    exact near_ratio hr rfl hj

theorem optimal_partition (hr : 0 < r) (hu : r ≤ 7) (K : ℝ) :
    WorksOnPartitions r K ↔ (if r = 3 then 187/37 else 2*(r:ℝ)-1) ≤ K := by
  change _ ↔ sharpPart r ≤ K
  constructor
  · intro h
    obtain ⟨x,g,q,e⟩ := attain_partition hr
    exact le_of_mul_le_mul_right (e.symm.trans_le (h x g)) q
  · intro h x g
    have q := (partition_unique hr rfl g).1
    exact (upper_partition hr hu x g).trans (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr q))

#print axioms Four.LP.upper_partition
#print axioms Four.LP.attain_partition
#print axioms Four.LP.optimal_partition

end LP
end Four
