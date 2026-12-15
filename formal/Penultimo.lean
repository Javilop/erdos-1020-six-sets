import Escala

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

lemma orient_size (hr : 0 < r) (ne : i ≠ j) :
    (pointing r i j).card = (n-2).choose (r-1) := by
  apply le_antisymm _ (pointing_size hr ne)
  let U := (univ : Edge n) \ ({i,j} : Edge n)
  have size : U.card = n-2 := by simp [U,card_sdiff_of_subset,ne]
  rw [← size,← card_powersetCard]
  refine card_le_card_of_injOn (fun A => A.erase i) ?_ ?_
  · intro A a
    obtain ⟨s,u,v⟩ := point_mem.mp a
    refine mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem u,s]⟩
    intro t ht
    obtain ⟨ti,ta⟩ := mem_erase.mp ht
    exact mem_sdiff.mpr ⟨mem_univ _,by simp [ti,show t ≠ j from fun e => v (e ▸ ta)]⟩
  · intro A a B b h
    simpa only [insert_erase (point_mem.mp a).2.1,insert_erase (point_mem.mp b).2.1] using
      congrArg (insert i) h

lemma omit_quiet_count (hr : 0 < r) (hn : 4*r = n) (hi : i.val+1 = n) (hj : j.val+2 = n) :
    ((pointing r i j).filter quiet).card = ballot (n-2) (r-1) := by
  let V := segment n (n-2)
  let H := quietLayer V (r-1)
  have off {A : Edge n} (a : A ∈ H) : i ∉ A ∧ j ∉ A := by
    have u := (in_quiet.mp a).1
    exact ⟨fun h => by have := segment_mem.mp (u h);omega,
      fun h => by have := segment_mem.mp (u h);omega⟩
  have eq : (pointing r i j).filter quiet = H.image (insert i) := by
    ext A
    constructor
    · intro a
      obtain ⟨p,q⟩ := mem_filter.mp a
      obtain ⟨s,u,v⟩ := point_mem.mp p
      refine mem_image.mpr ⟨A.erase i,in_quiet.mpr ⟨?_,by rw [card_erase_of_mem u,s],?_⟩,
        insert_erase u⟩
      · intro t h
        obtain ⟨ti,ta⟩ := mem_erase.mp h
        have ei : t.val ≠ i.val := fun e => ti (Fin.ext e)
        have ej : t.val ≠ j.val := fun e => v ((Fin.ext e : t=j) ▸ ta)
        exact segment_mem.mpr (by omega)
      · intro t ht
        have le : occ (A.erase i) t ≤ occ A t :=
          card_le_card (filter_subset_filter _ (erase_subset _ _))
        have := q t ht
        omega
    · intro a
      obtain ⟨B,h,rfl⟩ := mem_image.mp a
      obtain ⟨_,u,f⟩ := in_quiet.mp h
      have ne : j ≠ i := fun e => by subst j;omega
      exact mem_filter.mpr ⟨point_mem.mpr ⟨(card_insert_of_notMem (off h).1).trans (by omega),
        mem_insert_self _ _,by simp [ne,(off h).2]⟩,f.adjoin (by omega)⟩
  have inj : Set.InjOn (fun A : Edge n => insert i A) (↑H : Set (Edge n)) := by
    intro A a B b e
    simpa only [erase_insert (off a).1,erase_insert (off b).1] using
      congrArg (fun T : Edge n => T.erase i) e
  rw [eq,card_image_of_injOn inj]
  exact quiet_prefix _ (by omega) _

lemma ratio_pair (hr : 0 < r) (hn : 4*r = n) :
    r * ballot (n-2) (r-1) = (n-2).choose (r-1) := by
  have t := ballot_ratio (n-2) (r-1) (by omega)
  rw [show n-2-4*(r-1)+1=3 by omega,show n-2-(r-1)+1=3*r by omega, mul_assoc] at t
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) t

#print axioms Four.LP.orient_size
#print axioms Four.LP.omit_quiet_count
#print axioms Four.LP.ratio_pair

end LP

end Four
