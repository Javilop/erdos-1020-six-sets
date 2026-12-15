import IntercambioReal

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}
variable {U A B C D : Edge n} {i j : Fin n}

/-- Every last-point set whose elements lie in the final r+1 positions
    passes the fourfold test, since its last point is n-1 (zero based). -/
lemma late_zero (hr : 0 < r) (hn : 4*r = n) (G : Local x r)
    (a : A.card = r) (late : Disjoint A (segment n (3*r-1)))
    (last : i.val + 1 = n) (ai : i ∈ A) : x A = 0 := by
  have fit : Fits A A A A := by
    intro t ht
    by_cases full : t = n
    · rw [full,occ_last,a]
      omega
    by_cases near : t = i.val
    · have h := jumped (A:=A) i.isLt
      rw [last,occ_last,a,if_pos (show (⟨i.val,i.isLt⟩ : Fin n) ∈ A from ai)] at h
      rw [near]
      omega
    have cap : occ A t ≤ t - (3*r-1) := by
      by_cases small : t ≤ 3*r-1
      · have z := (empty_prefix A t).mpr (fun y hy => le_trans small
          (le_of_not_gt fun h => disjoint_left.mp late hy (segment_mem.mpr h)))
        omega
      have inc : segment n (3*r-1) ⊆ segment n t :=
        fun _ h => segment_mem.mpr (lt_of_lt_of_le (segment_mem.mp h) (by omega))
      have sub : cut A t ⊆ segment n t \ segment n (3*r-1) := by
        intro y h
        obtain ⟨hy,l⟩ := mem_filter.mp h
        exact mem_sdiff.mpr ⟨segment_mem.mpr l,disjoint_left.mp late hy⟩
      have le := card_le_card sub
      rw [card_sdiff_of_subset inc,segment_count ht,segment_count (by omega : 3*r-1 ≤ n)] at le
      exact le
    omega
  have h := G.avoid _ _ _ _ a a a a fit
  simp only [insert_eq_of_mem (mem_singleton_self A),sum_singleton] at h
  linarith [(G.range _ a).1]

/-- At optimality, any edge in the first 3r-1 places with at most
    one exception distinct from the last point has weight one. -/
lemma early_one (hr : 0 < r) (hn : 4*r = n) (G : Local x r)
    (e : size x r = ((n-1).choose r : ℝ)) (last : i.val + 1 = n)
    (a : A.card = r) (ne : i ≠ j) (sub : A ⊆ insert j (segment n (3*r-1))) :
    x A = 1 := by
  let W := insert j (segment n (3*r-1))
  have gap : i ∉ W := by
    simp only [W,mem_insert,segment_mem]
    omega
  have room : r + W.card ≤ n := by
    have h : W.card ≤ _ := card_insert_le j _
    rw [segment_count (by omega : 3*r-1 ≤ n)] at h
    omega
  obtain ⟨B,has,d,b⟩ := grow (A:={i}) (by simp;omega) (by simpa using gap) room
  have no := late_zero hr hn G b (d.mono_right (subset_insert _ _)) last
    (has (mem_singleton_self _))
  exact boundary_disjoint hr hn G e a b (d.symm.mono_left sub) no

#print axioms Four.LP.late_zero
#print axioms Four.LP.early_one

end LP

end Four
