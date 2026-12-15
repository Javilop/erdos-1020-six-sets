import CuatroResultados

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



/-- Family (7) of Frankl and Kupavskii, with s = 3 and zero-based points. -/
def candidate (n r i : ℕ) :=
  ((univ : Edge n).powersetCard r).filter (fun a => i ≤ (a ∩ segment n (4*i-1)).card)

lemma candidate_mem {a : Edge n} {i : ℕ} :
    a ∈ candidate n r i ↔ a.card = r ∧ i ≤ (a ∩ segment n (4*i-1)).card := by
  simp [candidate]

lemma candidate_ok {i : ℕ} (hi : 2 ≤ i) (le : i ≤ r) (hn : 4*r ≤ n) :
    Legal (candidate n r i) r ∧ LargeCover (candidate n r i) := by
  let S := segment n (4*i-1)
  have size : S.card = 4*i-1 := segment_count (by omega)
  refine ⟨⟨fun _ h => (candidate_mem.mp h).1,?_⟩,?_⟩
  · rintro ⟨M,sub,sz,ds⟩
    have d : (↑M : Set (Edge n)).PairwiseDisjoint (fun a => a ∩ S) :=
      fun _ h _ j ne => Disjoint.mono inter_subset_left inter_subset_left (ds h j ne)
    have inc : M.biUnion (fun a => a ∩ S) ⊆ S := by
      intro x hx
      obtain ⟨a,_,he⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp he).2
    have h := card_le_card inc
    rw [card_biUnion d,size] at h
    have high : ∑ _ ∈ M, i ≤ ∑ a ∈ M, (a ∩ S).card :=
      sum_le_sum fun _ ha => (candidate_mem.mp (sub ha)).2
    simp only [sum_const,smul_eq_mul,sz] at high
    have too : 4*i ≤ 4*i-1 := high.trans h
    omega
  · intro U u cov
    have lo := le_card_sdiff U S
    obtain ⟨B,hB,b⟩ := exists_subset_card_eq (show i ≤ (S \ U).card by omega)
    have ds : Disjoint B U := disjoint_left.mpr fun _ h => (mem_sdiff.mp (hB h)).2
    obtain ⟨A,inc,d,s⟩ := grow (r:=r) (by omega) ds (by omega)
    have small : B ⊆ A ∩ S := fun _ h => mem_inter.mpr ⟨inc h,(mem_sdiff.mp (hB h)).1⟩
    exact cov A (candidate_mem.mpr ⟨s,b.ge.trans (card_le_card small)⟩) d

lemma second_candidate (n r : ℕ) : candidate n r 2 = seven n r := by
  ext a
  rw [candidate_mem,in_seven,occ,cut_is]

lemma last_candidate (n r : ℕ) : candidate n r r = clique n r := by
  ext a
  rw [candidate_mem,clique,mem_powersetCard]
  constructor
  · rintro ⟨sz,le⟩
    have e := eq_of_subset_of_card_le inter_subset_left (sz.le.trans le)
    exact ⟨fun _ h => (mem_inter.mp (e.symm ▸ h)).2,sz⟩
  · rintro ⟨sub,sz⟩
    exact ⟨sz,by rw [inter_eq_left.mpr sub,sz]⟩

/-- Literally the maximum on the right of (21), using formula (20)
    for the Hilton--Milner construction. -/
def fkValue (n r : ℕ) := max (hmBound n r)
  ((Icc 2 r).sup (fun i => (candidate n r i).card))

theorem fk_identity (hr : 3 ≤ r) (hn : 4*r ≤ n)
    (v : NontrivialValue n r (expected n r)) :
    fkValue n r = expected n r := by
  cases r with
  | zero => omega
  | succ k =>
    have c := v.1
    unfold fkValue
    refine le_antisymm (max_le ?_ ?_) ?_
    · obtain ⟨F,L,H,e⟩ := lower_hm (k:=k) (n:=n) (by omega) (by omega)
      have bound := c F L H
      unfold hmBound
      rw [Nat.succ_sub_one]
      omega
    · apply Finset.sup_le
      intro i hi
      obtain ⟨l,u⟩ := mem_Icc.mp hi
      obtain ⟨L,h⟩ := candidate_ok l u hn
      exact c _ L h
    · have low (i : ℕ) (l : 2 ≤ i) (u : i ≤ k+1) :=
        Finset.le_sup (f:=fun i => (candidate n (k+1) i).card)
          (s:=Icc 2 (k+1)) (mem_Icc.mpr ⟨l,u⟩)
      unfold expected
      split
      · apply le_max_of_le_right
        have q := low _ (by omega) le_rfl
        rw [last_candidate,clique_size (by omega)] at q
        exact q
      split
      · apply le_max_of_le_right
        have q := low 2 le_rfl (by omega)
        rw [second_candidate,seven_count (by omega)] at q
        exact q
      · exact le_max_left _ _

#print axioms candidate_ok
#print axioms fk_identity

end Four
