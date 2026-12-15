import Cuadratica

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

/-- This witness is for PartitionTests. It need not pass the inequalities
    on lists with two or three different members. -/
noncomputable def flat (A : Edge n) : ℝ := if quiet A then 0 else 3/4

lemma flat_valid (n r : ℕ) : PartitionTests (flat (n:=n)) r := by
  constructor
  · intro A _
    unfold flat
    split <;> norm_num
  · intro Z _ q
    exact if_pos q
  · intro V _ _
    have h (i : Fin 4) : flat (V i) ≤ 3/4 := by unfold flat; split <;> norm_num
    have := sum_le_sum (s:=univ) (fun i _ => h i)
    norm_num at this
    exact this

lemma flat_size (n r : ℕ) :
    size (flat (n:=n)) r = (n.choose r:ℝ)*(3/4) - (ballot n r:ℝ)*(3/4) := by
  have t (A : Edge n) : flat A = 3/4 - (if quiet A then 3/4 else 0) := by
    unfold flat
    split <;> ring
  unfold size
  simp only [t,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  have z : ((layer n r).filter quiet).card = ballot n r := quiet_exact _ _
  rw [z,show (layer n r).card = n.choose r by simp [layer]]

lemma flat_holes (hr : 0 < r) (hn : 4*r = n) (hp : i.val+1 = n) :
    holes flat i r = ((n-1).choose r:ℝ)*(1/4) := by
  have t (A : Edge n) (a : A ∈ interiorLayer i r) : insideLoss flat A = 1/4 := by
    obtain ⟨u,v⟩ := mem_core.mp a
    have h : ¬quiet A := fun q => v (full_quiet hr hn hp u q)
    norm_num [insideLoss,flat,h]
  unfold holes
  rw [sum_congr rfl t,sum_const,nsmul_eq_mul]
  simp [interiorLayer]

theorem flat_ratio (hr : 0 < r) (hn : 4*r = n) :
    let q := ((n-1).choose r:ℝ) - size (flat (n:=n)) r
    0 < q ∧ (∑ A ∈ layer n r, |flat A - initial (n-1) A|) = ((3*(r:ℝ)-1)/2)*q := by
  intro q
  let i : Fin n := ⟨n-1,by omega⟩
  have hp : i.val+1=n := by simp [i];omega
  have w : (3*(r:ℝ)+1)*(ballot n r:ℝ) = (n.choose r:ℝ) := by exact_mod_cast ballot_whole hn
  have v : 4*((n-1).choose r:ℝ) = 3*(n.choose r:ℝ) := by
    rw [(boundary_degrees hr hn).1,(boundary_degrees hr hn).2]
    push_cast
    ring
  have deficit : q = (ballot n r:ℝ)*(3/4) := by
    unfold q
    rw [flat_size]
    linarith only [v]
  have pos : 0 < (ballot n r:ℝ) := by
    have le : 0 < (n.choose r:ℝ) := by exact_mod_cast Nat.choose_pos (show r ≤ n by omega)
    rw [← w] at le
    exact pos_of_mul_pos_right le (by positivity)
  have f := flat_valid n r
  obtain ⟨a,b⟩ := dist_start f hp
  change q = _ at b
  rw [flat_holes hr hn hp] at a b
  refine ⟨deficit.symm ▸ mul_pos pos (by norm_num),?_⟩
  rw [deficit]
  rw [deficit] at b
  linarith only [a,b,w,v]

#print axioms Four.LP.flat_valid
#print axioms Four.LP.flat_ratio

end LP

end Four
