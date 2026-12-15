import VotacionExacta

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

lemma boundary_degrees (hr : 0 < r) (hn : 4*r = n) :
    n.choose r = 4*(n-1).choose (r-1) ∧
    (n-1).choose r = 3*(n-1).choose (r-1) := by
  have t := Nat.add_one_mul_choose_eq (n-1) (r-1)
  rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel hr] at t
  have u := Nat.choose_succ_right_eq (n-1) (r-1)
  rw [Nat.sub_add_cancel hr,show n-1-(r-1)=3*r by omega] at u
  constructor
  · apply Nat.eq_of_mul_eq_mul_right hr
    rw [← t,← hn]
    ac_rfl
  · apply Nat.eq_of_mul_eq_mul_right hr
    rw [u]
    ac_rfl

lemma slope_ratio (hr : 0 < r) (hn : 4*r = n) :
    ballot n r * (36*r) ≤ 64*(n-2).choose (r-1) := by
  have eq := Nat.choose_mul_succ_eq (n-2) (r-1)
  rw [show n-2+1=n-1 by omega,show n-1-(r-1)=3*r by omega] at eq
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (3*r))
  calc
    _ = n.choose r * (36*r) := by rw [← mul_assoc,ballot_whole hn]
    _ = 48*((n-1).choose (r-1) * (3*r)) := by rw [(boundary_degrees hr hn).1];ring
    _ = (48*(n-1))*(n-2).choose (r-1) := by rw [← eq];ac_rfl
    _ ≤ ((3*r+1)*64)*(n-2).choose (r-1) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := mul_assoc _ _ _

def pointing (r : ℕ) (i j : Fin n) : Family n :=
  (layer n r).filter (fun A => i ∈ A ∧ j ∉ A)

lemma point_mem : A ∈ pointing r i j ↔ A.card = r ∧ i ∈ A ∧ j ∉ A := by
  simp [pointing,layer]

lemma pointing_size (hr : 0 < r) (ne : i ≠ j) :
    (n-2).choose (r-1) ≤ (pointing r i j).card := by
  let U := (univ : Edge n) \ ({i,j} : Edge n)
  have size : U.card = n-2 := by simp [U,card_sdiff_of_subset,ne]
  let T := U.powersetCard (r-1)
  have c : T.card = (n-2).choose (r-1) := by rw [show T = _ from rfl,card_powersetCard,size]
  have off {A : Edge n} (a : A ∈ T) : i ∉ A ∧ j ∉ A := by
    have u := (mem_powersetCard.mp a).1
    exact ⟨fun h => (mem_sdiff.mp (u h)).2 (by simp),fun h => (mem_sdiff.mp (u h)).2 (by simp)⟩
  rw [← c]
  refine card_le_card_of_injOn (insert i) ?_ ?_
  · intro A a
    have e := (mem_powersetCard.mp a).2
    exact point_mem.mpr ⟨(card_insert_of_notMem (off a).1).trans (by omega),
      mem_insert_self _ _,by simp [ne.symm,(off a).2]⟩
  · intro A a B b h
    simpa only [erase_insert (off a).1,erase_insert (off b).1] using
      congrArg (fun T : Edge n => T.erase i) h

#print axioms Four.LP.slope_ratio
#print axioms Four.LP.pointing_size

end LP

end Four
