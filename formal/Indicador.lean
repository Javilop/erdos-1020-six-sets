import CotasLP
import Plazos

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

variable {F : Family n}

def indicator (F : Family n) (A : Edge n) : ℝ := if A ∈ F then 1 else 0

lemma indicator_size (u : ∀ a ∈ F, a.card = r) :
    size (indicator F) r = (F.card : ℝ) := by
  have eq : (layer n r).filter (· ∈ F) = F := by
    ext A
    exact mem_filter.trans ⟨And.right,fun p =>
      ⟨mem_powersetCard.mpr ⟨subset_univ _,u A p⟩,p⟩⟩
  simp only [size,indicator,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one]

theorem indicator_feasible (G : Game F r) : Feasible (indicator F) r := by
  constructor
  · intro A _
    unfold indicator
    split <;> norm_num
  · intro A B a b h
    by_cases m : A ∈ F
    · have l := move_earlier G.sh A B m (a.trans b.symm) h
      simp [indicator,m,l]
    · simp only [indicator,if_neg m]
      split <;> norm_num
  · intro A B C D _ _ _ _ h
    have q : ∃ T ∈ ({A,B,C,D} : Family n), T ∉ F := by
      by_contra! h'
      exact G.no4 (h' A (by simp)) (h' B (by simp)) (h' C (by simp)) (h' D (by simp)) h
    obtain ⟨T,ht,no⟩ := q
    have le (t : Edge n) : 0 ≤ 1 - indicator F t := by unfold indicator;split <;> norm_num
    have z := single_le_sum (f:=fun t => 1-indicator F t) (fun u _ => le u) ht
    simpa [indicator,no] using z

lemma Local.at_most (G : Local x r) (V : Fin 4 → Edge n)
    (u : ∀ i, (V i).card = r) (dis : ∀ i j, i ≠ j → Disjoint (V i) (V j)) :
    ∑ i, x (V i) ≤ 3 := by
  have h : Fits (V 0) (V 1) (V 2) (V 3) := by
    intro t ht
    have T := (deadline_iff V).mpr ⟨V,fun _ => rfl,fun _ _ => le_rfl,dis⟩ t ht
    simpa only [Fin.sum_univ_four,add_assoc] using T
  have H := G.avoid _ _ _ _ (u 0) (u 1) (u 2) (u 3) h
  have l := H.trans (loss_add _ _ _ (G.range _ (u 0)).2)
  have f := loss_add x (V 1) {V 2,V 3} (G.range _ (u 1)).2
  have g := loss_add x (V 2) {V 3} (G.range _ (u 2)).2
  rw [sum_singleton] at g
  rw [Fin.sum_univ_four]
  linarith

theorem indicator_free (u : ∀ a ∈ F, a.card = r) (G : Local (indicator F) r) :
    ¬ HasMatching F 4 := by
  rintro ⟨M,sub,sz,dis⟩
  let e := (equivFinOfCardEq sz).symm
  let V (i : Fin 4) := (e i).val
  have fm (i : Fin 4) : V i ∈ M := (e i).property
  have ne (i j : Fin 4) (q : i ≠ j) : V i ≠ V j :=
    fun d => q (e.injective (Subtype.ext d))
  have p := G.at_most V (fun i => u _ (sub (fm i)))
    (fun i j a => dis (fm i) (fm j) (ne i j a))
  have one (i : Fin 4) : indicator F (V i) = 1 := if_pos (sub (fm i))
  norm_num [one] at p

#print axioms Four.LP.indicator_feasible
#print axioms Four.LP.indicator_free
#print axioms Four.LP.indicator_size

end LP

end Four
