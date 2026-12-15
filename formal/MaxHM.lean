import ControlHM

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


def hmBound (n r : ℕ) := star n r + 1 - (n-(r+3)).choose (r-1)

theorem lower_hm (hk : 1 ≤ k) (hn : k+1+3 ≤ n) :
    ∃ F : Family n, Legal F (k+1) ∧ LargeCover F ∧
      F.card + (n-(k+1+3)).choose k = star n (k+1) + 1 := by
  let L := segment n 2
  let c : Fin n := ⟨2,by omega⟩
  have cl : c ∉ L := by simp [L,c]
  have two : L.card = 2 := segment_count (by omega)
  have size : k+1 ≤ (univ \ insert c L).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_insert_of_notMem cl,two]
    omega
  obtain ⟨E,sub,sz⟩ := exists_subset_card_eq size
  have d : Disjoint E (insert c L) := disjoint_left.mpr fun _ h => (mem_sdiff.mp (sub h)).2
  exact ⟨hm L c E k,hm_ok two sz cl d,hm_cover two sz cl d hk hn,hm_size two sz cl d⟩

theorem exact_hm (hk : 1 ≤ k) (hn : k+1+3 ≤ n) (h : Omit n (k+1) (k+1+3) 1) :
    NontrivialValue n (k+1) (hmBound n (k+1)) := by
  obtain ⟨F,L,C,q⟩ := lower_hm hk hn
  refine ⟨?_,F,L,C,?_⟩
  · intro H legal nontriv
    obtain ⟨A,sz,G,O⟩ := shifted_nontrivial hn (by omega) legal nontriv
    have le := h A G O
    unfold hmBound
    omega
  · unfold hmBound
    rw [Nat.add_sub_cancel]
    omega

#print axioms exact_hm
end Four
