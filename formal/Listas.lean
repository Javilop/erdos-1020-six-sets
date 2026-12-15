import Intercambio
import Tres

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {H : Fin 3 → Family n} {A B C : Edge n} {i j : Fin n}

def HitsDraw (H : Fin 3 → Family n) (k : ℕ) :=
  ∀ a : Fin 3 → Edge n, (∀ i, (a i).card = k) →
    (∀ i j, i ≠ j → Disjoint (a i) (a j)) → ∃ i, a i ∈ H i

lemma exactly_one_list (u : ∀ i, ∀ e ∈ H i, e.card = k) (cap : 3*k ≤ n)
    (block : HitsDraw H k) (full : ∑ i, (H i).card = n.choose k)
    (a : Fin 3 → Edge n) (s : ∀ i, (a i).card = k)
    (dis : ∀ i j, i ≠ j → Disjoint (a i) (a j)) :
    ∑ i, bit (H i) (a i) = 1 := by
  apply same_at_every_draw (by omega : k ≤ n) H a u s (by simpa using full)
  right
  intro σ
  obtain ⟨i,hi⟩ := block (fun i => (a i).map σ.toEmbedding)
    (fun i => (card_map _).trans (s i))
    (fun _ _ ne => (disjoint_map σ.toEmbedding).mpr (dis _ _ ne))
  have step : bit (H i) ((a i).map σ.toEmbedding) = 1 := if_pos hi
  rw [← step]
  exact single_le_sum (f := fun i => bit (H i) ((a i).map σ.toEmbedding))
    (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma three_bits (u : ∀ i, ∀ e ∈ H i, e.card = k) (cap : 3*k ≤ n)
    (block : HitsDraw H k) (full : ∑ i, (H i).card = n.choose k)
    (a : A.card = k) (b : B.card = k) (c : C.card = k)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    bit (H 0) A + bit (H 1) B + bit (H 2) C = 1 := by
  let v : Fin 3 → Edge n := Fin.cons A (Fin.cons B (fun _ => C))
  have s (i : Fin 3) : (v i).card = k := by
    fin_cases i
    · exact a
    · exact b
    · exact c
  have ds (i j : Fin 3) (ne : i ≠ j) : Disjoint (v i) (v j) := by
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact ab
    · exact ac
    · exact ab.symm
    · exact (ne rfl).elim
    · exact bc
    · exact ac.symm
    · exact bc.symm
    · exact (ne rfl).elim
  have h := exactly_one_list u cap block full v s ds
  rw [Fin.sum_univ_three] at h
  exact h

lemma list_constant (u : ∀ i, ∀ e ∈ H i, e.card = k) (cap : 3*k+1 ≤ n)
    (block : HitsDraw H k) (full : ∑ i, (H i).card = n.choose k)
    (t : Fin 3) (a : A ∈ H t) (b : B.card = k) : B ∈ H t := by
  by_contra hb
  obtain ⟨R,x,y,rw',ne,xr,yr,yes,no⟩ :=
    boundary_edge (fun a => a ∈ H t) (u _ _ a) b a hb
  let W := insert x (insert y R)
  have room : 2*k + W.card ≤ n := by
    have := card_insert_le y R
    have h : W.card ≤ _ := card_insert_le x _
    omega
  obtain ⟨P,Q,p,q,pq,wp,wq⟩ := spare_two room
  have cmp {A B C : Edge n} := three_bits (A:=A) (B:=B) (C:=C) u (by omega) block full
  have r : R ⊆ W := (subset_insert _ _).trans (subset_insert _ _)
  have X : insert x R ⊆ W := insert_subset (mem_insert_self _ _) r
  have Y : insert y R ⊆ W := insert_subset (mem_insert_of_mem (mem_insert_self _ _)) r
  have sx := (card_insert_of_notMem xr).trans rw'
  have sy := (card_insert_of_notMem yr).trans rw'
  have e : bit (H t) (insert x R) = bit (H t) (insert y R) := by
    fin_cases t
    · change bit (H 0) _ = bit (H 0) _
      have := cmp sx p q (wp.mono_left X) (wq.mono_left X) pq
      have := cmp sy p q (wp.mono_left Y) (wq.mono_left Y) pq
      omega
    · change bit (H 1) _ = bit (H 1) _
      have := cmp p sx q (wp.mono_left X).symm pq (wq.mono_left X)
      have := cmp p sy q (wp.mono_left Y).symm pq (wq.mono_left Y)
      omega
    · change bit (H 2) _ = bit (H 2) _
      have := cmp p q sx pq (wp.mono_left X).symm (wq.mono_left X).symm
      have := cmp p q sy pq (wp.mono_left Y).symm (wq.mono_left Y).symm
      omega
  simp [bit,yes,no] at e

theorem one_full_list (u : ∀ i, ∀ e ∈ H i, e.card = k) (cap : 3*k+1 ≤ n)
    (block : HitsDraw H k) (lim : ∑ i, (H i).card ≤ n.choose k) :
    ∃ t, ∀ B : Edge n, B.card = k → B ∈ H t := by
  have size := show 3*k ≤ n by omega
  have full := lim.antisymm (three_lists H u size block)
  obtain ⟨i,hi⟩ := block (bunch3 size) (bsize3 size) (fun _ _ ne => bdis3 size ne)
  exact ⟨i,fun _ => list_constant u cap block full i hi⟩

#print axioms one_full_list

end Four
