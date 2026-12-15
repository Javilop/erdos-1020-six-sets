import TramoFinal

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}
variable {U A B C D : Edge n} {i j : Fin n}

/-- Swap an exceptional vertex with one in the initial segment.
    There are r-1 spare initial vertices on which either choice gives
    weight one. Two partitions differing by this swap give equality. -/
lemma avoiding_last (hr : 0 < r) (hn : 4*r = n) (G : Local x r)
    (e : size x r = ((n-1).choose r : ℝ)) {p : Fin n} (last : p.val + 1 = n)
    (a : A.card = r) (pa : p ∉ A) : x A = 1 := by
  let W := segment n (3*r-1)
  have w : W.card = 3*r-1 := segment_count (by omega)
  have pw : p ∉ W := by simp only [W,segment_mem];omega
  suffices ∀ d : ℕ, ∀ B : Edge n, (B \ W).card = d → B.card = r → p ∉ B → x B = 1 from
    this _ A rfl a pa
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro B hd b pb
    obtain ⟨j,jw,jb⟩ := not_subset.mp (show ¬ W ⊆ B from
      fun sub => by have := card_le_card sub;omega)
    have pj : p ≠ j := fun z => pw (z.symm ▸ jw)
    by_cases sub : B ⊆ W
    · exact early_one hr hn G e last b pj (sub.trans (subset_insert _ _))
    obtain ⟨i,ib,iw⟩ := not_subset.mp sub
    have pi : p ≠ i := fun z => pb (z.symm ▸ ib)
    have ne : i ≠ j := fun z => jb (z ▸ ib)
    let R := B.erase i
    have rr : R.card + 1 = r := (card_erase_add_one ib).trans b
    have jr : j ∉ R := fun h => jb (mem_of_mem_erase h)
    have ir : i ∉ R := notMem_erase _ _
    have E : insert i R = B := insert_erase ib
    have step : insert j R \ W ⊂ B \ W := by
      constructor
      · intro t h
        obtain ⟨ht,nt⟩ := mem_sdiff.mp h
        exact mem_sdiff.mpr ⟨mem_of_mem_erase ((mem_insert.mp ht).resolve_left
          (fun q => nt (q.symm ▸ jw))),nt⟩
      · intro sub'
        have h := (mem_sdiff.mp (sub' (mem_sdiff.mpr ⟨ib,iw⟩))).1
        exact ir ((mem_insert.mp h).resolve_left ne)
    have p' : p ∉ insert j R := by simp [pj,R,pb]
    have val := ih _ ((card_lt_card step).trans_eq hd) _ rfl
      ((card_insert_of_notMem jr).trans rr) p'
    let Y := insert j B
    have room : r - 1 ≤ (W \ Y).card := by
      have l := card_sdiff_add_card_inter W Y
      have h := card_le_card (show W ∩ Y ⊆ Y from inter_subset_right)
      have cap : Y.card ≤ _ := card_insert_le j B
      omega
    obtain ⟨T,ts,t⟩ := exists_subset_card_eq room
    have subw : T ⊆ W := ts.trans sdiff_subset
    have dis : Disjoint T Y := disjoint_left.mpr fun _ h => (mem_sdiff.mp (ts h)).2
    have it : i ∉ T := fun h => iw (subw h)
    have jt : j ∉ T := disjoint_left.mp dis.symm (mem_insert_self _ _)
    have rt : Disjoint R T :=
      dis.symm.mono_left (erase_subset _ _ |>.trans (subset_insert _ _))
    have ans := delta_step hr hn G e rr (show T.card+1=r by omega) ne ir jr it jt rt
      (early_one hr hn G e last ((card_insert_of_notMem it).trans (by omega)) pi
        (insert_subset_insert _ subw))
      (early_one hr hn G e last ((card_insert_of_notMem jt).trans (by omega)) pj
        (insert_subset_insert _ subw))
    rw [E,val] at ans
    exact ans

lemma containing_last (hr : 0 < r) (hn : 4*r = n) (G : Local x r)
    (e : size x r = ((n-1).choose r : ℝ)) {p : Fin n} (last : p.val + 1 = n)
    (a : A.card = r) (pa : p ∈ A) : x A = 0 := by
  obtain ⟨B,_,ba,b⟩ := grow (r:=r) (A:=∅) (U:=A) (by simp) (by simp) (by omega)
  obtain ⟨C,D,c,d,cd,uc,ud⟩ := spare_two (U:=A ∪ B) (r:=r)
    (by have := card_union_le A B; omega)
  have h := partition_exact hr hn G e a b c d ba.symm (uc.mono_left subset_union_left)
    (ud.mono_left subset_union_left) (uc.mono_left subset_union_right)
    (ud.mono_left subset_union_right) cd
  have pm : p ∈ A ∪ B := mem_union_left _ pa
  have l := avoiding_last hr hn G e last b (disjoint_left.mp ba.symm pa)
  have v := avoiding_last hr hn G e last c (disjoint_left.mp uc pm)
  have v' := avoiding_last hr hn G e last d (disjoint_left.mp ud pm)
  linarith

#print axioms Four.LP.avoiding_last
#print axioms Four.LP.containing_last

end LP

end Four
