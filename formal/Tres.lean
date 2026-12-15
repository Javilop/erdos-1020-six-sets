import Ultimo

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


def place3 (hn : 3*r ≤ n) (i : Fin 3) (j : Fin r) : Fin n :=
  ⟨i.val*r + j.val,by
    have le := Nat.mul_le_mul_right r i.isLt
    rw [Nat.succ_mul] at le
    omega⟩

def bunch3 (hn : 3*r ≤ n) (i : Fin 3) : Edge n := univ.image (place3 hn i)

lemma bsize3 (h : 3*r ≤ n) (i : Fin 3) : (bunch3 h i).card = r := by
  have inj : Function.Injective (place3 h i) := by
    intro x y he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he : i.val*r+x.val = i.val*r+y.val))
  rw [bunch3,card_image_of_injective _ inj]
  simp

lemma bdis3 (h : 3*r ≤ n) {i j : Fin 3} (ne : i ≠ j) :
    Disjoint (bunch3 h i) (bunch3 h j) := by
  have lt {a b : Fin 3} (u : a < b) (x y : Fin r) :
      place3 h a x < place3 h b y := by
    apply Fin.lt_def.mpr
    have v := Nat.mul_le_mul_right r (show a.val + 1 ≤ b.val from u)
    rw [Nat.succ_mul] at v
    dsimp [place3]
    omega
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  obtain ⟨y,_,he⟩ := mem_image.mp hw
  rcases ne.lt_or_gt with lo | hi
  · exact (lt lo x y).ne he.symm
  · exact (lt hi y x).ne he


/-- Three lists that block every ordered packing of three k-sets
    have combined size at least one full list. -/
theorem three_lists (H : Fin 3 → Family n)
    (u : ∀ i, ∀ e ∈ H i, e.card = k) (cap : 3*k ≤ n)
    (block : ∀ a : Fin 3 → Edge n, (∀ i, (a i).card = k) →
      (∀ i j, i ≠ j → Disjoint (a i) (a j)) → ∃ i, a i ∈ H i) :
    n.choose k ≤ ∑ i, (H i).card := by
  let B := bunch3 cap
  let p := Fintype.card (Equiv.Perm (Fin n))
  have lower (σ : Equiv.Perm (Fin n)) :
      1 ≤ ∑ i, bit (H i) ((B i).map σ.toEmbedding) := by
    obtain ⟨i,hi⟩ := block (fun i => (B i).map σ.toEmbedding)
      (fun i => (card_map _).trans (bsize3 cap i))
      (fun _ _ ne => (disjoint_map σ.toEmbedding).mpr (bdis3 cap ne))
    have step : bit (H i) ((B i).map σ.toEmbedding) = 1 := if_pos hi
    rw [← step]
    exact single_le_sum (f := fun i => bit (H i) ((B i).map σ.toEmbedding)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have lim : p ≤ ∑ i, visits (H i) (B i) := by
    unfold visits
    rw [sum_comm]
    have h := sum_le_sum (s := univ) (fun σ _ => lower σ)
    simpa [p] using h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p from Fintype.card_pos)
  rw [Nat.mul_comm p (n.choose k),mul_sum]
  calc
    _ ≤ n.choose k * ∑ i, visits (H i) (B i) := Nat.mul_le_mul_left _ lim
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => total_visits (H i) (u i) (bsize3 cap i)

end Four
