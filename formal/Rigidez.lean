import Textos

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {F : Family n} {C S : Edge n} {d cap ℓ : ℕ}

/-- Positive deficit and no triple strictly improving k/d. -/
def Saturates (F : Family n) (r k d : ℕ) : Prop :=
  F.card < star n r ∧ ∀ C : Edge n, C.card = 3 →
    k * star n r ≤ d * distance F (meetFamily C r) + k * F.card

lemma Saturates.near_contra (s : Saturates F r k d) (L : Legal F r)
    {u v : ℕ} (a : Near n r u v) (gap : u*d < k*v) : False :=
  gap.not_ge (smallest ⟨F,L,s⟩ a)

lemma Saturates.pay (s : Saturates F r k d) (le : d ≤ k) (c : C.card = 3) :
    (k-d)*star n r ≤ 2*d*(F \ meetFamily C r).card + (k-d)*F.card := by
  have t := s.2 C c
  rw [distance_rewrite F c le] at t
  apply Nat.le_of_add_le_add_left (a:=d*star n r)
  rwa [← add_mul,Nat.add_sub_of_le le]

lemma Saturates.cover (s : Saturates F r k d) (L : Legal F r) (hn : 3 ≤ n)
    (lt : d < k) : LargeCover F := by
  by_contra hb
  obtain ⟨C,c,h⟩ := (large_iff hn).mp hb
  have sub : F ⊆ meetFamily C r := fun _ h' => meet_mem.mpr ⟨L.unif _ h',h _ h'⟩
  have p := s.pay lt.le c
  rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty,mul_zero,zero_add] at p
  exact (Nat.mul_lt_mul_of_pos_left s.1 (Nat.sub_pos_of_lt lt)).not_ge p

lemma Saturates.high (s : Saturates F r k d) (L : Legal F r) (hn : 3 ≤ n)
    (le : d ≤ k)
    (arith : 2*d*cap*(n-r).choose 3 + (k-d)*cap*n.choose 3 <
      (k-d)*star n r*n.choose 3) : cap < F.card := by
  by_contra! low
  obtain ⟨C,c,avg⟩ := avoids_average L hn
  apply arith.not_ge
  apply (Nat.mul_le_mul_right (n.choose 3) (s.pay le c)).trans
  rw [add_mul,mul_assoc (2*d),mul_assoc (2*d)]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (avg.trans (Nat.mul_le_mul_right _ low)))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ low))

/-- Equality in the sharp ratio with nonzero deficit characterizes the
    complete model, at the single boundary size. -/
theorem rigidity (H : Within n r cap) (h : Tight r ℓ)
    (hr : 2 ≤ r) (hn : r+3 ≤ n) (size : 4*r-1 ≤ n) (le : d < k)
    (floor : (4*r-1).choose r ≤ cap+1+ℓ)
    (lt : (4*r-1).choose r < star n r)
    (eq : 2*d*(4*r-4).choose r + (k-d)*(4*r-1).choose r = (k-d)*star n r)
    (arith : 2*d*cap*(n-r).choose 3 + (k-d)*cap*n.choose 3 <
      (k-d)*star n r*n.choose 3) (L : Legal F r) :
    Saturates F r k d ↔ CompleteType F r := by
  constructor
  · intro s
    have large := s.cover L (by omega) le
    have high := s.high L (by omega) le.le arith
    obtain ⟨U,sz,sub⟩ := near_clique h hn size floor H F L large high
    obtain ⟨C,inc,c⟩ := exists_subset_card_eq (show 3 ≤ U.card by omega)
    have u := avoided_in L sub C
    rw [card_sdiff_of_subset inc,c,sz,show 4*r-1-3=4*r-4 by omega] at u
    refine ⟨U,sz,eq_of_subset_of_card_le (fun _ ha =>
      mem_powersetCard.mpr ⟨sub _ ha,L.unif _ ha⟩) ?_⟩
    rw [card_powersetCard,sz]
    have p := s.pay le.le c
    rw [← eq] at p
    have p' := p.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (2*d) u) _)
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left p') (Nat.sub_pos_of_lt le)
  · rintro ⟨U,sz,rfl⟩
    refine ⟨by rw [card_powersetCard,sz];exact lt,?_⟩
    intro C c
    have lb := avoided_all C U r
    rw [sz,c,show 4*r-1-3=4*r-4 by omega] at lb
    rw [distance_rewrite _ c le.le,card_powersetCard,sz]
    calc
      _ = d * star n r + (k-d)*star n r := by rw [← add_mul,Nat.add_sub_of_le le.le]
      _ ≤ _ := Nat.add_le_add_left (eq.ge.trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ lb) _)) _

#print axioms rigidity

end Four
