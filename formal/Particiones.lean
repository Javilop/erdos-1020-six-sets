import Recinto

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {G F : Family n} {U V A B C D : Edge n} {i j : Fin n} {l : ℕ}

def InSpan (F : Family n) (m : ℕ) := ∃ S : Edge n, S.card = m ∧ ∀ a ∈ F, a ⊆ S

structure Tight (r l : ℕ) : Prop where
  pos : 0 < r
  link : l < (2*r).choose (r-1)
  pair : 2*l < (2*r).choose r

theorem two_left (h : Tight r l) (v : V ⊆ U) (t : V.card = 2*r)
    (miss : (U.powersetCard r \ G).card ≤ l) :
    ∃ C ∈ G, ∃ D ∈ G, C ⊆ V ∧ D ⊆ V ∧ Disjoint C D := by
  let L := V.powersetCard r
  let H := U.powersetCard r \ G
  let flip := fun a : Edge n => V \ a
  have sm : (L \ G).card ≤ l :=
    le_trans (card_le_card (sdiff_subset_sdiff_left G (powersetCard_mono v))) miss
  by_contra! no
  have inj : (L ∩ G).card ≤ H.card := by
    refine card_le_card_of_injOn flip ?_ ?_
    · intro a ha
      obtain ⟨p,q⟩ := mem_inter.mp ha
      obtain ⟨s,e⟩ := mem_powersetCard.mp p
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset.trans v,?_⟩,?_⟩
      · unfold flip
        rw [card_sdiff_of_subset s,t,e]
        omega
      · exact fun hab => no a q (flip a) hab s sdiff_subset disjoint_sdiff
    · intro a ha b hb eq
      have u := (mem_powersetCard.mp (mem_inter.mp ha).1).1
      have w := (mem_powersetCard.mp (mem_inter.mp hb).1).1
      exact (Finset.sdiff_sdiff_eq_self u).symm.trans
        ((congrArg (fun x : Edge n => V \ x) eq).trans (Finset.sdiff_sdiff_eq_self w))
  have p := card_sdiff_add_card_inter L G
  have sz : L.card = (2*r).choose r := by rw [show L = V.powersetCard r from rfl,card_powersetCard,t]
  have low := inj.trans miss
  have high := h.pair
  omega

theorem one_tail (h : Tight r l) (v : V ⊆ U) (t : V.card = 2*r)
    (miss : (U.powersetCard r \ G).card ≤ l) (w : i ∈ U) (out : i ∉ V) :
    ∃ A : Edge n, A ⊆ V ∧ insert i A ∈ G := by
  by_contra! no
  have av (a) (ha : a ∈ V.powersetCard (r-1)) : i ∉ a :=
    fun m => out ((mem_powersetCard.mp ha).1 m)
  have sm : (V.powersetCard (r-1)).card ≤ (U.powersetCard r \ G).card := by
    refine card_le_card_of_injOn (insert i) ?_ ?_
    · intro a ha
      obtain ⟨s,e⟩ := mem_powersetCard.mp ha
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨insert_subset w (s.trans v),?_⟩,no a s⟩
      rw [card_insert_of_notMem (av _ ha),e,Nat.sub_add_cancel h.pos]
    · intro a ha b hb eq
      exact (erase_insert (av _ ha)).symm.trans
        ((congrArg (fun z : Edge n => z.erase i) eq).trans (erase_insert (av _ hb)))
  rw [card_powersetCard,t] at sm
  exact h.link.not_ge (sm.trans miss)

lemma no_four_members (h : Legal F r) (hr : 0 < r)
    (a : A ∈ F) (b : B ∈ F) (c : C ∈ F) (d : D ∈ F)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D) : False := by
  let v : Fin 4 → Edge n := Fin.cons A (Fin.cons B (Fin.cons C (fun _ => D)))
  have mem (i : Fin 4) : v i ∈ F := by
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
  have dis (i j : Fin 4) (ne : i ≠ j) : Disjoint (v i) (v j) := by
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact ab
    · exact ac
    · exact ad
    · exact ab.symm
    · exact (ne rfl).elim
    · exact bc
    · exact bd
    · exact ac.symm
    · exact bc.symm
    · exact (ne rfl).elim
    · exact cd
    · exact ad.symm
    · exact bd.symm
    · exact cd.symm
    · exact (ne rfl).elim
  have less := at_most_three F h.free v dis
    (fun i => card_pos.mp ((h.unif _ (mem i)).symm ▸ hr))
  have val (i : Fin 4) (_ : i ∈ (univ : Finset (Fin 4))) : bit F (v i) = 1 := by
    simp [bit,mem]
  rw [sum_const_nat val] at less
  simp at less

end Four
