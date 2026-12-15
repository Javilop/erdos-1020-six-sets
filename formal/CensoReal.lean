import Indicador

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

lemma visits (x : Edge n → ℝ) {A : Edge n} (s : A.card = r) :
    (n.choose r : ℝ) * (∑ σ : Equiv.Perm (Fin n), x (A.map σ.toEmbedding)) =
       (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * size x r := by
  have eq : (∑ σ : Equiv.Perm (Fin n), x (A.map σ.toEmbedding)) =
      ∑ B ∈ layer n r, x B * (Four.visits {B} A : ℝ) := by
    simp only [Four.visits,Nat.cast_sum,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro σ _
    have mem : A.map σ.toEmbedding ∈ layer n r :=
      mem_powersetCard.mpr ⟨subset_univ _,(card_map _).trans s⟩
    simp [bit,mem,mul_ite]
  unfold size
  rw [eq,mul_sum,mul_sum]
  apply sum_congr rfl
  intro B h
  have u : ∀ a ∈ ({B} : Family n), a.card = r := by
    intro a ha
    rw [mem_singleton.mp ha]
    exact (mem_powersetCard.mp h).2
  rw [mul_left_comm,← Nat.cast_mul,total_visits _ u s,card_singleton,mul_one,mul_comm]

lemma census (hr : 0 < r) (hn : 4*r = n) (x : Edge n → ℝ)
    (V : Fin 4 → Edge n) (u : ∀ i, (V i).card = r) :
    (n.choose r : ℝ) * ((∑ σ : Equiv.Perm (Fin n), ∑ i, x ((V i).map σ.toEmbedding)) -
      ∑ _ : Equiv.Perm (Fin n), (3:ℝ)) =
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * 4 * (size x r - ((n-1).choose r : ℝ)) := by
  have fact := Nat.choose_mul_succ_eq (n-1) r
  rw [show n-1+1 = n by omega,show n-r = 3*r by omega] at fact
  have eq : r * (4 * (n-1).choose r) = r * (3 * n.choose r) := by
    calc
      _ = (n-1).choose r * (4*r) := by ac_rfl
      _ = n.choose r * (3*r) := by rw [hn,fact]
      _ = _ := by ac_rfl
  have same : 4 * ((n-1).choose r : ℝ) = 3 * (n.choose r:ℝ) := by
    exact_mod_cast Nat.eq_of_mul_eq_mul_left hr eq
  rw [mul_sub,sum_comm,mul_sum]
  simp only [visits x (u _),sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_ofNat]
  linarith only [congrArg (fun t : ℝ => (Fintype.card (Equiv.Perm (Fin n)):ℝ)*t) same]

lemma Local.partition_upper (hr : 0 < r) (hn : 4*r = n) (G : Local x r) :
    size x r ≤ ((n-1).choose r : ℝ) := by
  let V := bunch hn
  have le : (∑ σ : Equiv.Perm (Fin n), ∑ i, x ((V i).map σ.toEmbedding))
      ≤ ∑ _ : Equiv.Perm (Fin n), (3:ℝ) := by
    refine sum_le_sum fun σ _ => G.at_most _ ?_ ?_
    · intro i
      rw [card_map,bsize]
    · exact fun _ _ ne => (disjoint_map σ.toEmbedding).mpr (bdis hn ne)
  have f := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) (n.choose r))
    (sub_nonpos.mpr le)
  rw [census hr hn x V (bsize hn)] at f
  apply sub_nonpos.mp
  exact nonpos_of_mul_nonpos_right f (mul_pos (by exact_mod_cast Fintype.card_pos) (by norm_num))

lemma Local.partitions (hr : 0 < r) (hn : 4*r = n) (G : Local x r)
    (e : size x r = ((n-1).choose r:ℝ)) (V : Fin 4 → Edge n)
    (u : ∀ i, (V i).card = r) (dis : ∀ i j, i ≠ j → Disjoint (V i) (V j)) :
    ∑ i, x (V i) = 3 := by
  let f (σ : Equiv.Perm (Fin n)) := ∑ i, x ((V i).map σ.toEmbedding)
  have le (σ : Equiv.Perm (Fin n)) : f σ ≤ 3 := by
    refine G.at_most _ (fun i => (card_map _).trans (u i)) ?_
    exact fun _ _ ne => (disjoint_map σ.toEmbedding).mpr (dis _ _ ne)
  have eq : (∑ σ, f σ) = ∑ _ : Equiv.Perm (Fin n), (3:ℝ) := by
    have H := census hr hn x V u
    rw [e,sub_self,mul_zero] at H
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (by
      exact ne_of_gt (by exact_mod_cast Nat.choose_pos (show r ≤ n by omega))))
  have special : f (Equiv.refl (Fin n)) = 3 := by
    by_contra hb
    exact eq.not_lt (sum_lt_sum (fun σ _ => le σ)
      ⟨_,mem_univ _,lt_of_le_of_ne (le _) hb⟩)
  simpa [f] using special

#print axioms Four.LP.Local.partition_upper
#print axioms Four.LP.Local.partitions

end LP

end Four
