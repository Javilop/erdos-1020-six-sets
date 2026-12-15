import Extender

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {F : Family n} {C S : Edge n} {m d : ℕ}

lemma exterior_filter (L : Legal F r) (C : Edge n) :
    F \ meetFamily C r = F.filter (fun a => Disjoint a C) := by
  ext a
  simp only [mem_sdiff,mem_filter,meet_mem]
  apply and_congr_right
  intro ha
  simp [L.unif _ ha]

/-- Exact incidence count for triples missing a member. -/
theorem avoids_average (L : Legal F r) (hn : 3 ≤ n) :
    ∃ C : Edge n, C.card = 3 ∧
      (F \ meetFamily C r).card * n.choose 3 ≤ F.card * (n-r).choose 3 := by
  let T := (univ : Edge n).powersetCard 3
  have ts : T.card = n.choose 3 := by simp [T,card_powersetCard]
  have ne : T.Nonempty := ⟨segment n 3,mem_powersetCard.mpr
    ⟨subset_univ _,segment_count hn⟩⟩
  have one (a : Edge n) (ha : a ∈ F) :
      ∑ C ∈ T, (if Disjoint a C then 1 else 0 : ℕ) = (n-r).choose 3 := by
    have e : T.filter (fun C => Disjoint a C) = (univ \ a).powersetCard 3 := by
      ext C
      have h : C ⊆ univ \ a ↔ Disjoint a C := by
        rw [disjoint_comm]
        simp [subset_iff,disjoint_left]
      simp only [T,mem_filter,mem_powersetCard,subset_univ,true_and,h,and_comm]
    rw [sum_boole,e,Nat.cast_id,card_powersetCard,card_sdiff_of_subset (subset_univ a),
      card_univ,Fintype.card_fin,L.unif a ha]
  have tot : ∑ C ∈ T, (F \ meetFamily C r).card = F.card * (n-r).choose 3 := by
    calc
      _ = ∑ C ∈ T, ∑ a ∈ F, (if Disjoint a C then 1 else 0 : ℕ) := by
        apply sum_congr rfl
        intro C _
        rw [sum_boole,Nat.cast_id,exterior_filter L]
      _ = ∑ _ ∈ F, (n-r).choose 3 := by rw [sum_comm];exact sum_congr rfl one
      _ = _ := by rw [sum_const,smul_eq_mul]
  by_contra hb
  push Not at hb
  have h := sum_lt_sum_of_nonempty (f:=fun _ => F.card * (n-r).choose 3)
    (g:=fun C => (F \ meetFamily C r).card * n.choose 3) ne
    (fun C hc => hb C (mem_powersetCard.mp hc).2)
  rw [sum_const,smul_eq_mul,← sum_mul,tot,ts,mul_comm] at h
  exact h.false

lemma avoided_in (L : Legal F r) (inc : ∀ a ∈ F, a ⊆ S) (C : Edge n) :
    (F \ meetFamily C r).card ≤ (S \ C).card.choose r := by
  rw [exterior_filter L,← card_powersetCard]
  apply card_le_card
  intro a ha
  obtain ⟨h,d⟩ := mem_filter.mp ha
  exact mem_powersetCard.mpr ⟨fun _ hx => mem_sdiff.mpr
    ⟨inc _ h hx,disjoint_left.mp d hx⟩,L.unif _ h⟩

lemma avoided_all (C S : Edge n) (r : ℕ) :
    (S.card-C.card).choose r ≤ (S.powersetCard r \ meetFamily C r).card := by
  apply (Nat.choose_le_choose r (le_card_sdiff C S)).trans
  rw [← card_powersetCard]
  apply card_le_card
  intro a ha
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp ha
  exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨sub.trans sdiff_subset,sz⟩,
    fun h => (meet_mem.mp h).2 (Disjoint.mono_left sub sdiff_disjoint)⟩

/-- Rational constants k/d are kept as a pair, with no division or rounding. -/
def Near (n r k d : ℕ) : Prop :=
  ∀ F : Family n, Legal F r → ∃ C : Edge n, C.card = 3 ∧
    d * distance F (meetFamily C r) + k * F.card ≤ k * star n r

def Realized (n r k d : ℕ) : Prop :=
  ∃ F : Family n, Legal F r ∧ F.card < star n r ∧
    ∀ C : Edge n, C.card = 3 →
      k * star n r ≤ d * distance F (meetFamily C r) + k * F.card

lemma distance_rewrite (F : Family n) (hc : C.card = 3) (le : d ≤ k) :
    d * distance F (meetFamily C r) + k * F.card =
      d * star n r + (2*d*(F \ meetFamily C r).card + (k-d)*F.card) := by
  have h := distance_id F (meetFamily C r)
  rw [meet_count hc] at h
  calc
    _ = d * (distance F (meetFamily C r) + F.card) + (k-d)*F.card := by
      rw [mul_add,add_assoc,← add_mul,Nat.add_sub_of_le le]
    _ = _ := by rw [h];ring

#print axioms avoids_average

end Four
