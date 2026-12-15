import Penultimo

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

noncomputable def nearClique (j : Fin n) (A : Edge n) : ℝ :=
  if j ∈ A ∨ quiet A then 0 else 1

lemma near_valid (hn : 4*r = n) (j : Fin n) : PartitionTests (nearClique j) r := by
  constructor
  · intro A _
    unfold nearClique
    split <;> norm_num
  · intro Z _ q
    exact if_pos (Or.inr q)
  · intro V h d
    have size : (univ.biUnion V).card = n := by
      rw [card_biUnion (fun _ _ _ _ ne => d _ _ ne),sum_const_nat (fun i _ => h i),
        card_univ,Fintype.card_fin,hn]
    have eq : univ.biUnion V = univ := eq_univ_of_card _ (by rw [size,Fintype.card_fin])
    obtain ⟨k,_,wk⟩ := mem_biUnion.mp (eq.symm ▸ (mem_univ j) : j ∈ univ.biUnion V)
    have w : nearClique j (V k) = 0 := if_pos (Or.inl wk)
    have le (i : Fin 4) : nearClique j (V i) ≤ 1 := by unfold nearClique; split <;> norm_num
    have t := sum_le_sum (s:=univ.erase k) (fun i _ => le i)
    rw [← sum_erase_add _ _ (mem_univ k),w,add_zero]
    apply t.trans
    norm_num [card_erase_of_mem]

lemma near_dist (hr : 0 < r) (hn : 4*r = n) (hi : i.val+1 = n) (hj : j.val+2 = n) :
    holes (nearClique j) i r = ((n-2).choose (r-1):ℝ) ∧
    escaped (nearClique j) i r = ((n-2).choose (r-1):ℝ) - (ballot (n-2) (r-1):ℝ) := by
  have ne : i ≠ j := by intro e; subst j;omega
  constructor
  · have term (A : Edge n) (a : A ∈ interiorLayer i r) :
        insideLoss (nearClique j) A = if j ∈ A then 1 else 0 := by
      obtain ⟨s,v⟩ := mem_core.mp a
      have q : ¬quiet A := fun u => v (full_quiet hr hn hi s u)
      simp only [insideLoss,nearClique,q,or_false];split <;> norm_num
    have e : (interiorLayer i r).filter (fun A => j ∈ A) = pointing r j i := by
      ext A
      rw [mem_filter,mem_core,point_mem]
      tauto
    unfold holes
    rw [sum_congr rfl term,← sum_filter,e,sum_const,nsmul_eq_mul,mul_one,orient_size hr ne.symm]
  · have e : (throughLayer i r).filter (fun A => j ∉ A) = pointing r i j := by
      ext A
      rw [mem_filter,mem_rim,point_mem]
      tauto
    have term (A : Edge n) : nearClique j A =
        if j ∉ A then 1-(if quiet A then 1 else 0) else 0 := by
      unfold nearClique
      by_cases ja : j ∈ A
      · simp [ja]
      · by_cases q : quiet A <;> simp [ja,q]
    unfold escaped
    simp only [term,← sum_filter,e,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
      orient_size hr ne,omit_quiet_count hr hn hi hj]

theorem near_ratio (hr : 0 < r) (hn : 4*r = n) (hj : j.val+2 = n) :
    let q := ((n-1).choose r:ℝ) - size (nearClique j) r
    0 < q ∧ (∑ A ∈ layer n r, |nearClique j A - initial (n-1) A|) =
      (2*(r:ℝ)-1)*q := by
  intro q
  let i : Fin n := ⟨n-1,by omega⟩
  have hi : i.val+1=n := by simp [i];omega
  obtain ⟨a,b⟩ := near_dist hr hn hi hj
  obtain ⟨f,g⟩ := dist_start (near_valid hn j) hi
  rw [a,b] at f g
  have d : q = (ballot (n-2) (r-1):ℝ) := by unfold q;rw [g];ring
  have t : (r:ℝ)*ballot (n-2) (r-1) = ((n-2).choose (r-1):ℝ) := by
    exact_mod_cast ratio_pair hr hn
  have pos : 0 < ((n-2).choose (r-1):ℝ) := by
    exact_mod_cast Nat.choose_pos (show r-1 ≤ n-2 by omega)
  rw [← t] at pos
  rw [d]
  exact ⟨pos_of_mul_pos_right pos (by positivity),by linarith only [f,t]⟩

#print axioms Four.LP.near_valid
#print axioms Four.LP.near_ratio

end LP

end Four
