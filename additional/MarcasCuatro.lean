import Bandejas

open Finset Erdos1020Proof
namespace Four.Next
variable {n : ℕ} {S : Edge n} {w : Edge n → Fin 3 → ℕ}
set_option maxHeartbeats 1800000
set_option Elab.async false

/-- At most two of four marks can be distributed among the three
    petals. In each such distribution some petal is a hole. -/
def Protected (S : Edge n) (w : Edge n → Fin 3 → ℕ) : Prop :=
  ∀ R ⊆ S, R.card ≤ 2 → ∀ p : Fin 3 → Edge n,
    (∀ i, p i ⊆ R) → (∀ i j, i ≠ j → Disjoint (p i) (p j)) →
      ∃ i, 1 ≤ w (p i) i

def markedCount (S : Edge n) (j : ℕ) (w : Edge n → Fin 3 → ℕ) :=
  ∑ P ∈ S.powersetCard j, ∑ i, w P i

lemma marked_low (s : S.card = 4) (protect : Protected S w) :
    (1 ≤ ∑ i, w ∅ i) ∧
    ((3 ≤ ∑ i, w ∅ i) ∨ (2 ≤ ∑ i, w ∅ i) ∧ 3 ≤ markedCount S 1 w ∨
      4 ≤ markedCount S 1 w ∧ 6 ≤ markedCount S 2 w) := by
  obtain ⟨i,hi⟩ := protect ∅ (empty_subset _) (by simp) (fun _ => ∅)
    (fun _ => Subset.rfl) (by simp)
  have lower := single_le_sum (f:=w ∅) (fun _ _ => Nat.zero_le _) (mem_univ i)
  refine ⟨le_trans hi lower,?_⟩
  by_cases large : 3 ≤ ∑ j, w ∅ j
  · exact Or.inl large
  right
  by_cases other : ∃ j, j ≠ i ∧ 1 ≤ w ∅ j
  · obtain ⟨j,ne,hj⟩ := other
    have eq := sum_erase_add (univ : Finset (Fin 3)) (w ∅) (mem_univ i)
    have low := single_le_sum (f:=w ∅) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨ne,mem_univ j⟩)
    left
    refine ⟨by omega,?_⟩
    by_cases h : ∀ P ∈ S.powersetCard 1, 1 ≤ w P i
    · have a := sum_le_sum (s:=S.powersetCard 1) (f:=fun _ => 1)
        (g:=fun P => ∑ l, w P l) fun p hp =>
        (h p hp).trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
      rw [sum_const,card_powersetCard,s,smul_eq_mul] at a
      exact le_trans (by decide) a
    push Not at h
    obtain ⟨P,hP,h0⟩ := h
    have miss (k : Fin 3) (ki : k ≠ i) (kj : k ≠ j) : w ∅ k < 1 := by
      have es := sum_erase_add ((univ : Finset (Fin 3)).erase i) (w ∅)
        (mem_erase.mpr ⟨ne,mem_univ j⟩)
      have ev := single_le_sum (f:=w ∅) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨kj,mem_erase.mpr ⟨ki,mem_univ k⟩⟩)
      omega
    have all (Q : Edge n) (hQ : Q ∈ (S.powersetCard 1).erase P) : 1 ≤ ∑ l, w Q l := by
      obtain ⟨diff,q⟩ := mem_erase.mp hQ
      obtain ⟨ps,pc⟩ := mem_powersetCard.mp hP
      obtain ⟨qs,qc⟩ := mem_powersetCard.mp q
      have ds : Disjoint P Q := by
        obtain ⟨x,xx⟩ := card_eq_one.mp pc
        obtain ⟨y,yy⟩ := card_eq_one.mp qc
        rw [xx,yy]
        exact disjoint_singleton.mpr (fun e => diff (by rw [xx,yy,e]))
      let p (l : Fin 3) : Edge n := if l=i then P else if l=j then Q else ∅
      have sub (l) : p l ⊆ P ∪ Q := by
        unfold p
        split
        · exact subset_union_left
        split
        · exact subset_union_right
        exact empty_subset _
      have sep (a b) (ab : a ≠ b) : Disjoint (p a) (p b) := by
        unfold p
        split_ifs <;> simp_all only [disjoint_empty_left,disjoint_empty_right] <;> grind
      obtain ⟨l,u⟩ := protect (P ∪ Q) (union_subset ps qs)
        (by rw [card_union_of_disjoint ds,pc,qc]) p sub sep
      by_cases li : l=i
      · simp [p,li] at u
        omega
      by_cases lj : l=j
      · rw [show p l = Q by simp [p,lj,ne]] at u
        exact u.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l))
      · rw [show p l = ∅ by simp [p,li,lj]] at u
        exact False.elim ((Nat.not_lt_of_le u) (miss l li lj))
    have v := sum_le_sum (s:=(S.powersetCard 1).erase P) all
    rw [sum_const,card_erase_of_mem hP,card_powersetCard,s,smul_eq_mul] at v
    exact (le_trans (by decide : 3 ≤ (Nat.choose 4 1 - 1)*1) v).trans
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _))
  · right
    have all (r : ℕ) (hr : r ≤ 2) : (4 : ℕ).choose r ≤ markedCount S r w := by
      have each (P) (m : P ∈ S.powersetCard r) : 1 ≤ ∑ l, w P l := by
        obtain ⟨sub,sz⟩ := mem_powersetCard.mp m
        let p (l : Fin 3) : Edge n := if l=i then P else ∅
        have inc (l) : p l ⊆ P := by unfold p; split <;> simp
        have ds (l a) (e : l ≠ a) : Disjoint (p l) (p a) := by
          unfold p
          split_ifs <;> simp_all only [disjoint_empty_left,disjoint_empty_right]
          grind
        obtain ⟨j,u⟩ := protect P sub (sz.trans_le hr) p inc ds
        by_cases ji : j=i
        · rw [show p j = P by simp [p,ji]] at u
          exact u.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j))
        · rw [show p j = ∅ by simp [p,ji]] at u
          exact False.elim (other ⟨j,ji,u⟩)
      have b := sum_le_sum (s:=S.powersetCard r) each
      rw [sum_const,card_powersetCard,s,smul_eq_mul,mul_one] at b
      exact b
    exact ⟨all 1 (by decide),all 2 (by decide)⟩

def markLoss (t : ℕ) :=
  min (3*t.choose 5) (min (2*t.choose 5 + 3*t.choose 4)
    (t.choose 5 + 4*t.choose 4 + 6*t.choose 3))

theorem marked_loss (t : ℕ) (s : S.card = 4) (protect : Protected S w) :
    markLoss t ≤ t.choose 5 * (∑ i, w ∅ i) +
      t.choose 4 * markedCount S 1 w + t.choose 3 * markedCount S 2 w := by
  obtain ⟨bare, cases⟩ := marked_low s protect
  have ha := Nat.mul_le_mul_left (t.choose 5) bare
  unfold markLoss
  rcases cases with h|⟨h,u⟩|⟨h,u⟩
  · have := Nat.mul_le_mul_left (t.choose 5) h
    omega
  · have := Nat.mul_le_mul_left (t.choose 5) h
    have := Nat.mul_le_mul_left (t.choose 4) u
    omega
  · have := Nat.mul_le_mul_left (t.choose 4) h
    have := Nat.mul_le_mul_left (t.choose 3) u
    omega

#print axioms marked_loss
end Four.Next
