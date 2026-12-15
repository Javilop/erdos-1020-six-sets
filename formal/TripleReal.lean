import SeccionReal
import Centros

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

def central (A : Edge n) : ℝ := if occ A 3 = 0 then 0 else 1

lemma mem_central {A : Edge n} (u : A.card = r) :
    A ∈ meetFamily (segment n 3) r ↔ occ A 3 ≠ 0 := by
  simp [meet_mem,u,empty_prefix,disjoint_left]

lemma central_size (hn : 3 ≤ n) (r : ℕ) :
    size (central (n:=n)) r = (star n r:ℝ) := by
  have e : (layer n r).filter (fun a => occ a 3 ≠ 0) = meetFamily (segment n 3) r := by
    ext a
    simp only [mem_filter,layer,mem_powersetCard,subset_univ,true_and]
    exact ⟨fun h => (mem_central h.1).mpr h.2,fun h => ⟨(meet_mem.mp h).1,
      (mem_central (meet_mem.mp h).1).mp h⟩⟩
  have aux (a : Edge n) : central a = if occ a 3 ≠ 0 then 1 else 0 := by
    unfold central;split <;> simp_all
  unfold size
  simp only [aux,← sum_filter,e,sum_const,meet_count (segment_count hn)]
  simp

lemma central_feasible (hn : 3 ≤ n) (r : ℕ) :
    Feasible (central (n:=n)) r := by
  constructor
  · intro a _
    unfold central
    split <;> norm_num
  · intro a b _ _ h
    specialize h 3 hn
    unfold central
    split <;> split <;> first | norm_num1;done | omega
  · intro a b c d _ _ _ _ h
    have q := h 3 hn
    have v : ∃ t ∈ ({a,b,c,d} : Family n), occ t 3 = 0 := by
      by_contra! h'
      have p := h' a (by simp)
      have p' := h' b (by simp)
      have p'' := h' c (by simp)
      have p''' := h' d (by simp)
      omega
    obtain ⟨y,hy,zero⟩ := v
    have le (t : Edge n) : 0 ≤ 1 - central t := by unfold central;split <;> norm_num
    have z := single_le_sum (f:=fun t => 1-central t) (fun u _ => le u) hy
    exact (show 1 ≤ 1 - central y by simp [central,zero]).trans z

lemma Feasible.no_outer_single (G : Feasible x 1) {A : Edge n}
    (h : A.card = 1) (e : occ A 3 = 0) : x A = 0 := by
  apply G.zero h
  intro t _
  by_cases small : t ≤ 3
  · have h0 := (empty_prefix A t).mpr (fun x hx =>
        small.trans ((empty_prefix A 3).mp e x hx))
    simp [h0]
  have h1 : occ A t ≤ 1 := by rw [← h]; exact card_filter_le _ _
  omega

lemma base1 (hn : 3 ≤ n) : StableReal n 1 := by
  intro x G
  have mx : size x 1 ≤ (star n 1 : ℝ) := by
    rw [← central_size hn]
    apply sum_le_sum
    intro A a
    have h := (mem_powersetCard.mp a).2
    unfold central
    split
    · next q => exact (G.no_outer_single h q).le
    · exact (G.range _ h).2
  have e : size (exterior x) 1 = 0 := by
    apply sum_eq_zero
    intro A a
    unfold exterior
    split
    · next q => exact G.no_outer_single (mem_powersetCard.mp a).2 q
    · rfl
  linarith

#print axioms Four.LP.central_feasible
#print axioms Four.LP.base1

end LP

end Four
