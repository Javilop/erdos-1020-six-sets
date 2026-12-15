import Tres

open Finset Erdos1020Proof
namespace Four.Next
variable {n k : ℕ}
set_option maxHeartbeats 1300000
set_option Elab.async false

/-- In a packing of three (k+1)-sets, one set may be replaced
    by a k-subset of itself. Its missing list is then W. -/
def MixedBlock (k : ℕ) (H W : Fin 3 → Family n) : Prop :=
  ∀ (a : Fin 3 → Edge n), (∀ i, (a i).card = k+1) →
    (∀ i j, i ≠ j → Disjoint (a i) (a j)) →
    ∀ (j : Fin 3) (w : Edge n), w ⊆ a j → w.card = k →
      w ∈ W j ∨ ∃ i, i ≠ j ∧ a i ∈ H i

lemma per_packing (H W : Fin 3 → Family n) (bl : MixedBlock k H W)
    (a b : Fin 3 → Edge n) (ha : ∀ i, (a i).card = k+1)
    (ds : ∀ i j, i ≠ j → Disjoint (a i) (a j))
    (sub : ∀ i, b i ⊆ a i) (sz : ∀ i, (b i).card = k) :
    3 ≤ 2 * ∑ i, bit (H i) (a i) + ∑ i, bit (W i) (b i) := by
  let X (i) := bit (H i) (a i)
  let Y (i) := bit (W i) (b i)
  have each (j : Fin 3) : 1 + X j ≤ Y j + ∑ i, X i := by
    have e := sum_erase_add (univ : Finset (Fin 3)) X (mem_univ j)
    rcases bl a ha ds j (b j) (sub j) (sz j) with h | ⟨i,ne,h⟩
    · have eq : Y j = 1 := if_pos h
      omega
    · have eq : X i = 1 := if_pos h
      have u := single_le_sum (f:=X) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨ne,mem_univ i⟩)
      omega
  have v := sum_le_sum (s:=univ) (fun j _ => each j)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,smul_eq_mul] at v
  change 3 ≤ 2 * ∑ i, X i + ∑ i, Y i
  omega

lemma sum_visits {r : ℕ} (H : Fin 3 → Family n) (a : Fin 3 → Edge n)
    (sz : ∀ i, ∀ e ∈ H i, e.card = r) (ha : ∀ i, (a i).card = r) :
    n.choose r * (∑ i, visits (H i) (a i)) =
      Fintype.card (Equiv.Perm (Fin n)) * ∑ i, (H i).card := by
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun i _ => total_visits _ (sz i) (ha i)

theorem weighted_lists (H W : Fin 3 → Family n) (bl : MixedBlock k H W)
    (hH : ∀ i, ∀ e ∈ H i, e.card = k+1)
    (hW : ∀ i, ∀ e ∈ W i, e.card = k) (cap : 3*(k+1) ≤ n) :
    2 * n.choose (k+1) * n.choose k ≤
      n.choose k * (∑ i, (H i).card) + n.choose (k+1) * (∑ i, (W i).card) := by
  let a := bunch3 cap
  have ha (i) : (a i).card = k+1 := bsize3 cap i
  have ex (i) : ∃ t ⊆ a i, t.card = k :=
    exists_subset_card_eq ((Nat.le_succ k).trans (ha i).ge)
  choose b sub hb using ex
  have u0 (σ : Equiv.Perm (Fin n)) := per_packing H W bl
    (fun i => (a i).map σ.toEmbedding) (fun i => (b i).map σ.toEmbedding)
    (fun i => (card_map _).trans (ha i))
    (fun _ _ ne => (disjoint_map σ.toEmbedding).mpr (bdis3 cap ne))
    (fun i => map_subset_map.mpr (sub i)) (fun i => (card_map _).trans (hb i))
  have u (σ : Equiv.Perm (Fin n)) :
      2 ≤ ∑ i, bit (H i) ((a i).map σ.toEmbedding) +
          ∑ i, bit (W i) ((b i).map σ.toEmbedding) := by
    have := u0 σ
    omega
  let p := Fintype.card (Equiv.Perm (Fin n))
  have lim : p * 2 ≤ ∑ i, visits (H i) (a i) + ∑ i, visits (W i) (b i) := by
    have v := sum_le_sum (s:=univ) (fun σ _ => u σ)
    rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,
      sum_comm (f:=fun (σ : Equiv.Perm (Fin n)) i => bit (H i) ((a i).map σ.toEmbedding)),
      sum_comm (f:=fun (σ : Equiv.Perm (Fin n)) i => bit (W i) ((b i).map σ.toEmbedding))] at v
    exact v
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p from Fintype.card_pos)
  have e := sum_visits (r:=k+1) H a hH ha
  have f := sum_visits (r:=k) W b hW hb
  unfold p at *
  linarith only [Nat.mul_le_mul_right (n.choose (k+1)*n.choose k) lim,
    congrArg (fun z : ℕ => n.choose k * z) e,
    congrArg (fun z : ℕ => n.choose (k+1) * z) f]

/-- The extra cost is one full list of (k-1)-sets for each of the
    two special points. Here k in the formula is the shorter length. -/
lemma combine_two {A B h u v : ℕ} (a : 0 < A) (cut : 2*B ≤ A) (lo : A ≤ h)
    (hu : 2*A*B ≤ B*h + A*u) (hv : 2*A*B ≤ B*h + A*v) :
    A+2*B ≤ h+u+v := by
  apply Nat.le_of_mul_le_mul_left _ a
  have nonneg := Nat.mul_le_mul_right (h-A) cut
  rw [Nat.mul_sub,Nat.mul_sub] at nonneg
  have r := Nat.mul_le_mul_left (2*B) lo
  have s := Nat.mul_le_mul_left A lo
  have t : 2*B*h + A*A ≤ A*h + 2*B*A := by omega
  linarith only [hu,hv,t]

lemma long_lists (cap : 3*(k+1) ≤ n) : 2*n.choose k ≤ n.choose (k+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
  rw [Nat.choose_succ_right_eq]
  have v := Nat.mul_le_mul_left (n.choose k) (show 2*(k+1) ≤ n-k by omega)
  linarith only [v]

def twoLoss (n k : ℕ) := n.choose (k+1)+2*n.choose k

#print axioms combine_two
#print axioms weighted_lists
end Four.Next
