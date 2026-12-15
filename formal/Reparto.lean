import Particiones
import ControlHM

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {p b : ℕ}

lemma same_at_every_draw (h : k ≤ n) (H : Fin p → Family n) (B : Fin p → Edge n)
    (u : ∀ i, ∀ e ∈ H i, e.card = k) (s : ∀ i, (B i).card = k)
    (full : ∑ i, (H i).card = n.choose k * b)
    (constant : (∀ σ : Equiv.Perm (Fin n), ∑ i, bit (H i) ((B i).map σ.toEmbedding) ≤ b)
        ∨ (∀ σ : Equiv.Perm (Fin n), b ≤ ∑ i, bit (H i) ((B i).map σ.toEmbedding))) :
    ∑ i, bit (H i) (B i) = b := by
  let G := Equiv.Perm (Fin n)
  let f (σ : G) := ∑ i, bit (H i) ((B i).map σ.toEmbedding)
  have eq : ∑ σ : G, f σ = ∑ _ : G, b := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos h)
    unfold f
    rw [sum_comm,mul_sum]
    calc
      _ = ∑ i, Fintype.card G * (H i).card :=
        sum_congr rfl fun i _ => total_visits (H i) (u i) (s i)
      _ = _ := by rw [← mul_sum,full,sum_const,card_univ,smul_eq_mul];ac_rfl
  have special : f (Equiv.refl (Fin n)) = b := by
    rcases constant with low|high
    · by_contra hb
      exact eq.not_lt (sum_lt_sum (fun σ _ => low σ)
        ⟨_,mem_univ _,lt_of_le_of_ne (low _) hb⟩)
    · by_contra hb
      exact eq.symm.not_lt (sum_lt_sum (fun σ _ => high σ)
        ⟨_,mem_univ _,lt_of_le_of_ne (high _) (Ne.symm hb)⟩)
  simpa [f] using special

variable {F : Family n} {U A B C D : Edge n} {i j : Fin n}

lemma every_partition (hr : 0 < r) (hn : 4*r = n) (L : Legal F r)
    (e : F.card = (n-1).choose r)
    (a : A.card = r) (b : B.card = r) (c : C.card = r) (d : D.card = r)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D) :
    bit F A + bit F B + bit F C + bit F D = 3 := by
  let v : Fin 4 → Edge n := Fin.cons A (Fin.cons B (Fin.cons C (fun _ => D)))
  have width (i : Fin 4) : (v i).card = r := by
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
  have dis (i j : Fin 4) (ne : i ≠ j) : Disjoint (v i) (v j) := by
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact ab
    · exact ac
    · exact ad
    · exact ab.symm
    · exact (ne rfl).elim
    · exact bc
    · exact bd
    · exact ac.symm
    · exact bc.symm
    · exact (ne rfl).elim
    · exact cd
    · exact ad.symm
    · exact bd.symm
    · exact cd.symm
    · exact (ne rfl).elim
  have full : ∑ _ : Fin 4, F.card = n.choose r * 3 := by
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,e]
    have fact := Nat.choose_mul_succ_eq (n-1) r
    rw [show n-1+1 = n by omega,show n-r = 3*r by omega] at fact
    apply Nat.eq_of_mul_eq_mul_left hr
    calc
      _ = (n-1).choose r * (4*r) := by ac_rfl
      _ = n.choose r * (3*r) := by rw [hn,fact]
      _ = _ := by ac_rfl
  have cap (σ : Equiv.Perm (Fin n)) : ∑ i, bit F ((v i).map σ.toEmbedding) ≤ 3 := by
    apply at_most_three F L.free
    · exact fun i j ne => (disjoint_map σ.toEmbedding).mpr (dis _ _ ne)
    · intro i
      exact card_pos.mp (by rw [card_map,width];exact hr)
  have eq := same_at_every_draw (by omega : r ≤ n) (fun _ => F) v
    (fun _ => L.unif) width full (Or.inl cap)
  rw [Fin.sum_univ_four] at eq
  exact eq

/-- Two fresh, disjoint edges outside a prescribed set. -/
lemma spare_two (size : 2*r + U.card ≤ n) :
    ∃ C D : Edge n, C.card = r ∧ D.card = r ∧
      Disjoint C D ∧ Disjoint U C ∧ Disjoint U D := by
  obtain ⟨C,_,cu,c⟩ := grow (A:=∅) (U:=U) (r:=r) (by simp) (by simp) (by omega)
  obtain ⟨D,_,du,d⟩ := grow (A:=∅) (U:=U ∪ C) (r:=r) (by simp) (by simp)
    (by have := card_union_le U C;omega)
  exact ⟨C,D,c,d,Disjoint.mono_left subset_union_right du.symm,cu.symm,
    Disjoint.mono_left subset_union_left du.symm⟩

#print axioms every_partition

end Four
