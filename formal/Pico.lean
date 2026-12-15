import Promedio

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {F : Family n} {C S : Edge n} {m d cap ℓ : ℕ}

lemma direct_cost (hc : C.card = 3) (le : d ≤ k)
    (cov : 2*d*(F \ meetFamily C r).card + (k-d)*F.card ≤ (k-d)*star n r) :
    d * distance F (meetFamily C r) + k * F.card ≤ k * star n r := by
  rw [distance_rewrite F hc le]
  apply (Nat.add_le_add_left cov _).trans
  rw [← add_mul,Nat.add_sub_of_le le]

lemma covered_cost (L : Legal F r) (le : d ≤ k)
    (hc : C.card = 3) (cov : Hits F C) :
    d * distance F (meetFamily C r) + k * F.card ≤ k * star n r := by
  have sub : F ⊆ meetFamily C r := fun _ h => meet_mem.mpr ⟨L.unif _ h,cov _ h⟩
  apply direct_cost hc le
  rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty,mul_zero,zero_add]
  exact Nat.mul_le_mul_left _ ((card_le_card sub).trans (meet_count hc).le)

lemma critical_cost (L : Legal F r) (hn : 3 ≤ n) (le : d ≤ k)
    (low : F.card ≤ cap)
    (arith : 2*d*cap*(n-r).choose 3 + (k-d)*cap*n.choose 3 ≤
      (k-d)*star n r*n.choose 3) :
    ∃ C : Edge n, C.card = 3 ∧
      d * distance F (meetFamily C r) + k * F.card ≤ k * star n r := by
  obtain ⟨C,c,avg⟩ := avoids_average L hn
  refine ⟨C,c,direct_cost c le ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hn)
  rw [add_mul,mul_assoc (2*d)]
  apply le_trans _ arith
  rw [mul_assoc (2*d)]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (avg.trans (Nat.mul_le_mul_right _ low)))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ low))

/-- The arithmetic conditions on the discrete break point are checked
    separately in each of the four ranks. -/
theorem critical_case (H : Within n r cap) (h : Tight r ℓ)
    (hr : 2 ≤ r) (hn : r+3 ≤ n) (size : 4*r-1 ≤ n) (le : d ≤ k)
    (floor : (4*r-1).choose r ≤ cap+1+ℓ)
    (lt : (4*r-1).choose r < star n r)
    (eq : 2*d*(4*r-4).choose r + (k-d)*(4*r-1).choose r = (k-d)*star n r)
    (arith : 2*d*cap*(n-r).choose 3 + (k-d)*cap*n.choose 3 ≤
      (k-d)*star n r*n.choose 3) :
    Near n r k d ∧ Realized n r k d := by
  constructor
  · intro F L
    by_cases large : LargeCover F
    · by_cases lo : F.card ≤ cap
      · exact critical_cost L (by omega) le lo arith
      obtain ⟨S,sz,sub⟩ := near_clique h hn size floor H F L large (by omega)
      obtain ⟨C,inc,c⟩ := exists_subset_card_eq (show 3 ≤ S.card by omega)
      refine ⟨C,c,direct_cost c le ?_⟩
      have outside := avoided_in L sub C
      rw [card_sdiff_of_subset inc,c,sz,show 4*r-1-3=4*r-4 by omega] at outside
      have all : F ⊆ S.powersetCard r := fun _ ha =>
        mem_powersetCard.mpr ⟨sub _ ha,L.unif _ ha⟩
      have bound := card_le_card all
      rw [card_powersetCard,sz] at bound
      exact (Nat.add_le_add (Nat.mul_le_mul_left _ outside)
        (Nat.mul_le_mul_left _ bound)).trans eq.le
    obtain ⟨C,c,cov⟩ := (large_iff (by omega)).mp large
    exact ⟨C,c,covered_cost L le c cov⟩
  · refine ⟨clique n r,(clique_ok hr size).1,(clique_size size).trans_lt lt,?_⟩
    intro C c
    have lb := avoided_all C (segment n (4*r-1)) r
    rw [segment_count size,c,show 4*r-1-3=4*r-4 by omega] at lb
    rw [distance_rewrite _ c le,clique_size size]
    calc
      _ = d * star n r + (k-d)*star n r := by rw [← add_mul,Nat.add_sub_of_le le]
      _ ≤ _ := Nat.add_le_add_left (eq.ge.trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ lb) _)) _

#print axioms critical_case

end Four
