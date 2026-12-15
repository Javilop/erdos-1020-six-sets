import Votacion

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

/-- Over an initial segment the lower bound is exact. -/
theorem quiet_prefix (m : ℕ) (hm : m ≤ n) (k : ℕ) :
    (quietLayer (segment n m) k).card = ballot m k := by
  refine le_antisymm ?_ (by simpa only [segment_count hm] using quiet_count (segment n m) k)
  induction m generalizing k with
  | zero =>
    have zero := segment_count hm
    have le := card_filter_le ((segment n 0).powersetCard k) quiet
    rw [card_powersetCard,zero] at le
    cases k with
    | zero => exact le
    | succ k =>
      rw [Nat.choose_eq_zero_of_lt (by omega)] at le
      exact le.trans (Nat.zero_le _)
  | succ m ih =>
    cases k with
    | zero =>
      have le := card_filter_le ((segment n (m+1)).powersetCard 0) quiet
      rw [card_powersetCard,Nat.choose_zero_right] at le
      exact le
    | succ k =>
      let H := quietLayer (segment n (m+1)) (k+1)
      let j : Fin n := ⟨m,hm⟩
      have inside {A} (a : A ∈ H) {t} (ht : t ∈ A) := segment_mem.mp ((in_quiet.mp a).1 ht)
      have cut {t : Fin n} (ht : t.val < m+1) (ne : t ≠ j) : t ∈ segment n m := by
        have h : t.val ≠ m := fun q => ne (Fin.ext q)
        exact segment_mem.mpr (by omega)
      rw [ballot]
      split
      · let B := quietLayer (segment n m) (k+1)
        let C := quietLayer (segment n m) k
        have sub : H ⊆ B ∪ C.image (insert j) := by
          intro A a
          obtain ⟨_,u,f⟩ := in_quiet.mp a
          by_cases h : j ∈ A
          · have q : quiet (A.erase j) := by
              intro t ht
              have le : occ (A.erase j) t ≤ occ A t :=
                card_le_card (filter_subset_filter _ (erase_subset _ _))
              have := f t ht
              omega
            apply mem_union_right
            refine mem_image.mpr ⟨A.erase j,in_quiet.mpr ⟨?_,?_,q⟩,insert_erase h⟩
            · intro t ht
              exact cut (inside a (mem_of_mem_erase ht)) (mem_erase.mp ht).1
            · rw [card_erase_of_mem h,u];rfl
          · apply mem_union_left
            exact in_quiet.mpr ⟨fun _ ht => cut (inside a ht) (fun e => h (e ▸ ht)),u,f⟩
        exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
          (ih (by omega) _) (card_image_le.trans (ih (by omega) _))))
      · rename_i h
        have zero : H = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr ?_
          intro A a
          obtain ⟨_,u,f⟩ := in_quiet.mp a
          have l := f (m+1) hm
          rw [occ,Four.cut,filter_true_of_mem (fun _ ht => inside a ht),u] at l
          exact h l
        change H.card ≤ 0
        rw [zero];exact le_rfl

theorem quiet_exact (n r : ℕ) :
    (quietLayer (univ : Edge n) r).card = ballot n r := by
  have e : segment n n = univ := eq_univ_of_card _
    (by rw [segment_count le_rfl,Fintype.card_fin])
  rw [← e]
  exact quiet_prefix _ le_rfl _

#print axioms Four.LP.quiet_prefix
#print axioms Four.LP.quiet_exact

end LP

end Four
