import Margen5
import Frontera

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}

/-- All rank r members meeting the central set C. -/
def meetFamily (C : Edge n) (r : ℕ) : Family n :=
  (univ : Finset (Fin n)).powersetCard r \ (univ \ C).powersetCard r

lemma meet_mem {a C : Edge n} : a ∈ meetFamily C r ↔ a.card = r ∧ ¬ Disjoint a C := by
  have he : a ⊆ univ \ C ↔ Disjoint a C := by
    simp [subset_iff,disjoint_left]
  simp only [meetFamily,mem_sdiff,mem_powersetCard,subset_univ,true_and,he]
  tauto

lemma meet_count {C : Edge n} (hc : C.card = 3) : (meetFamily C r).card = star n r := by
  unfold meetFamily star
  rw [card_sdiff_of_subset (powersetCard_mono sdiff_subset),card_powersetCard,card_powersetCard,
    card_sdiff_of_subset (subset_univ C),card_univ,Fintype.card_fin,hc]

/-- Initial segment of length t. -/
def segment (n t : ℕ) : Edge n := univ.filter (fun x => x.val < t)

@[simp] lemma segment_mem {x : Fin n} {t : ℕ} : x ∈ segment n t ↔ x.val < t := by simp [segment]

lemma segment_count {t : ℕ} (ht : t ≤ n) : (segment n t).card = t := by
  apply Eq.trans _ (card_range t)
  apply card_bij (fun i _ => i.val)
  · intro i hi; exact mem_range.mpr (segment_mem.mp hi)
  · intro _ _ _ _ e; exact Fin.ext e
  · intro i hi
    have H := mem_range.mp hi
    exact ⟨⟨i,H.trans_le ht⟩,segment_mem.mpr H,rfl⟩

lemma outs_eq {F : Family n} (u : ∀ a ∈ F, a.card = r) :
    outs F = F \ meetFamily (segment n 3) r := by
  ext a
  simp only [outs,mem_filter,mem_sdiff,meet_mem]
  apply and_congr_right
  intro ha
  simp [u a ha,empty_prefix,disjoint_left]

def distance (F H : Family n) := (F \ H).card + (H \ F).card

lemma distance_id (F H : Family n) :
    distance F H + F.card = H.card + 2 * (F \ H).card := by
  have h := card_sdiff_add_card_inter F H
  have k := card_sdiff_add_card_inter H F
  rw [inter_comm] at k
  unfold distance
  omega

lemma dist_bound {F : Family n} (hn : 3 ≤ n) (S : Stable n r) (G : Game F r) :
    distance F (meetFamily (segment n 3) r) + 200 * F.card ≤ 200 * star n r := by
  have h := S F G
  have d := distance_id F (meetFamily (segment n 3) r)
  rw [outs_eq G.uniform] at h
  rw [meet_count (segment_count hn)] at d
  omega

lemma full_if_covered {F : Family n} (u : ∀ a ∈ F, a.card = r)
    {C : Edge n} (c : C.card = 3) (cov : ∀ a ∈ F, ¬Disjoint a C) (h : F.card = star n r) :
    F = meetFamily C r := by
  apply eq_of_subset_of_card_le
  · intro a ha
    exact meet_mem.mpr ⟨u a ha,cov a ha⟩
  · rw [meet_count c,h]

lemma first_max {F : Family n} (hn : 3 ≤ n) (S : Stable n r) (G : Game F r)
    (h : F.card = star n r) : F = meetFamily (segment n 3) r := by
  have a := dist_bound hn S G
  rw [h] at a
  unfold distance at a
  exact eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp
    (card_eq_zero.mp (by omega))) (by rw [meet_count (segment_count hn),h])

#print axioms first_max
end Four
