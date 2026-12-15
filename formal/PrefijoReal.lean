import ExtremoReal

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

def initial (t : ℕ) (A : Edge n) : ℝ := if A ⊆ segment n t then 1 else 0

lemma initial_local {t : ℕ} (ht : t ≤ n) (small : t < 4*r) :
    Local (initial (n:=n) t) r := by
  constructor
  · intro A _
    unfold initial
    split <;> norm_num
  · intro A B C D a b c d h
    have q := h t ht
    have u (E : Edge n) (e : E.card = r) (sub : E ⊆ segment n t) : occ E t = r := by
      unfold occ cut
      rw [filter_true_of_mem (fun _ m => segment_mem.mp (sub m)), e]
    have no : ∃ T ∈ ({A,B,C,D} : Family n), ¬ T ⊆ segment n t := by
      by_contra! h'
      rw [u _ a (h' A (by simp)),u _ b (h' B (by simp)),u _ c (h' C (by simp)),
        u _ d (h' D (by simp))] at q
      omega
    obtain ⟨T,ht',sub⟩ := no
    have le (t' : Edge n) : 0 ≤ 1 - initial t t' := by unfold initial;split <;> norm_num
    have z := single_le_sum (f:=fun a => 1-initial t a) (fun u' _ => le u') ht'
    exact (show 1 ≤ 1-initial t T by simp [initial,sub]).trans z

lemma initial_size {t : ℕ} (ht : t ≤ n) (r : ℕ) :
    size (initial (n:=n) t) r = (t.choose r:ℝ) := by
  have eq : (layer n r).filter (· ⊆ segment n t) = (segment n t).powersetCard r := by
    ext A
    simp [layer,and_comm]
  simp only [size,initial,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,card_powersetCard,
    segment_count ht]

lemma Local.short (G : Local x r) :
    size x r ≤ (n.choose r:ℝ) ∧ (size x r = (n.choose r:ℝ) →
       ∀ A : Edge n, A.card = r → x A = initial n A) := by
  have cnt : ∑ _ ∈ layer n r, (1:ℝ) = (n.choose r:ℝ) := by simp [layer]
  have le (A : Edge n) (a : A ∈ layer n r) := (G.range _ (mem_powersetCard.mp a).2).2
  have full (A : Edge n) : A ⊆ segment n n := fun i _ => segment_mem.mpr i.isLt
  refine ⟨(sum_le_sum le).trans_eq cnt,?_⟩
  intro e A a
  rw [initial,if_pos (full _)]
  by_contra ne
  have lt : size x r < ∑ _ ∈ layer n r, (1:ℝ) := sum_lt_sum le
    ⟨A,mem_powersetCard.mpr ⟨subset_univ _,a⟩,lt_of_le_of_ne (G.range A a).2 ne⟩
  exact e.not_lt (lt.trans_eq cnt)

lemma Local.long (hr : 0 < r) (hn : 4*r = n) (G : Local x r)
    (e : size x r = ((n-1).choose r:ℝ)) :
    ∀ A : Edge n, A.card = r → x A = initial (n-1) A := by
  let i : Fin n := ⟨n-1,by omega⟩
  have w : i.val + 1 = n := by simp [i];omega
  intro A a
  by_cases present : i ∈ A
  · have no : ¬ A ⊆ segment n (n-1) := fun h =>
      (Nat.lt_irrefl _) (show n-1 < n-1 from segment_mem.mp (h present))
    rw [initial,if_neg no]
    exact containing_last hr hn G e w a present
  · have yes : A ⊆ segment n (n-1) := by
      intro j hj
      have ne : j.val ≠ i.val := fun h => present ((Fin.ext h : j = i) ▸ hj)
      exact segment_mem.mpr (by omega)
    rw [initial,if_pos yes]
    exact avoiding_last hr hn G e w a present

#print axioms Four.LP.Local.long
#print axioms Four.LP.initial_local
#print axioms Four.LP.initial_size

end LP

end Four
