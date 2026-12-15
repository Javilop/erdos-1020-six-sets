import Enlace
import Base2
import Base3
import Clases4

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}

def Sharp (n r b : ℕ) : Prop :=
  Claim n r b ∧ ∃ F : Family n, (∀ a ∈ F, a.card = r) ∧ ¬ HasMatching F 4 ∧ F.card = b

lemma lowerStar (h : 3 ≤ n) (r : ℕ) :
    ∃ F : Family n, (∀ a ∈ F, a.card = r) ∧ ¬ HasMatching F 4 ∧ F.card = star n r := by
  let V := (univ : Finset (Fin n))
  have card : V.card = n := by simp [V]
  obtain ⟨C,hC,cn⟩ := exists_subset_card_eq (show 3 ≤ V.card from (by omega))
  let W := V \ C
  have wc : W.card = n-3 := by rw [show W = V \ C from rfl,card_sdiff_of_subset hC,card,cn]
  let F := V.powersetCard r \ W.powersetCard r
  have unif : ∀ a ∈ F, a.card = r := fun a ha =>
    (mem_powersetCard.mp (mem_sdiff.mp ha).1).2
  refine ⟨F,unif,?_,?_⟩
  · rintro ⟨M,sub,sz,dis⟩
    have meet (a : Edge n) (ha : a ∈ M) : (a ∩ C).Nonempty := by
      by_contra hb
      have hw : a ⊆ W := by
        intro x hx
        exact mem_sdiff.mpr ⟨mem_univ _,
          fun hc => hb ⟨x,mem_inter.mpr ⟨hx,hc⟩⟩⟩
      exact (mem_sdiff.mp (sub ha)).2 (mem_powersetCard.mpr ⟨hw,unif a (sub ha)⟩)
    have hdis : (↑M : Set (Edge n)).PairwiseDisjoint (fun a => a ∩ C) := by
      intro a ha b hb ne
      exact Disjoint.mono inter_subset_left inter_subset_left (dis ha hb ne)
    have b : M.biUnion (fun a => a ∩ C) ⊆ C := by
      intro x hx
      obtain ⟨a,_,he⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp he).2
    have large : 4 ≤ C.card := by
      calc
        4 = ∑ _ ∈ M, (1:ℕ) := by simp [sz]
        _ ≤ ∑ a ∈ M, (a ∩ C).card := sum_le_sum fun a ha => card_pos.mpr (meet a ha)
        _ = _ := (card_biUnion hdis).symm
        _ ≤ _ := card_le_card b
    omega
  · have sub : W.powersetCard r ⊆ V.powersetCard r :=
      powersetCard_mono sdiff_subset
    unfold F star
    rw [card_sdiff_of_subset sub,card_powersetCard,card_powersetCard,card,wc]

lemma singles (hn : 3 ≤ n) : Claim n 1 (star n 1) := by
  intro F hno free
  have e : star n 1 = 3 := by unfold star; rw [Nat.choose_one_right,Nat.choose_one_right];omega
  rw [e]
  by_contra hb
  obtain ⟨M,hM,sz⟩ := exists_subset_card_eq (show 4 ≤ F.card by omega)
  apply free
  refine ⟨M,hM,sz,?_⟩
  intro a ha b hb ne
  obtain ⟨x,rfl⟩ := card_eq_one.mp (hno a (hM ha))
  obtain ⟨y,rfl⟩ := card_eq_one.mp (hno b (hM hb))
  exact disjoint_singleton.mpr (fun z => ne (by rw [z]))

lemma raise {m : ℕ} (hm : 3 ≤ m) (hr : 4*(r+1) ≤ m+1)
    (base : Claim m (r+1) (star m (r+1)))
    (link : ∀ n ≥ m, Claim n r (star n r)) :
    ∀ n ≥ m, Claim n (r+1) (star n (r+1)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ k hk hi => exact extend (hm.trans hk) (by omega) hi (link k hk)

lemma level2 : ∀ n ≥ 13, Claim n 2 (star n 2) := by
  apply raise (by decide) (by decide)
  · exact upper2
  · intro n hn
    exact singles (by omega)
lemma level3 : ∀ n ≥ 13, Claim n 3 (star n 3) := by
  apply raise (by decide) (by decide)
  · exact upper3
  · exact level2
lemma level4 : ∀ n ≥ 17, Claim n 4 (star n 4) := by
  apply raise (by decide) (by decide)
  · exact upper4
  · intro n hn
    exact level3 n (by omega)

theorem sharp3 (hn : 13 ≤ n) : Sharp n 3 (star n 3) :=
  ⟨level3 n hn,lowerStar (by omega) _⟩
theorem sharp4 (hn : 17 ≤ n) : Sharp n 4 (star n 4) :=
  ⟨level4 n hn,lowerStar (by omega) _⟩

#print axioms sharp4
end Four
