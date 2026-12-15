import Inicio

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}

variable {F : Family n} {a : Edge n} {z : ℕ}

lemma occ_bound (a : Edge n) {t : ℕ} (ht : t ≤ n) : occ a t ≤ t := by
  have sub : cut a t ⊆ segment n t :=
    fun _ hx => segment_mem.mpr (mem_filter.mp hx).2
  exact (card_le_card sub).trans (segment_count ht).le

theorem Game.with_last (G : Game F r) {m : ℕ}
    (mem : face n z ∈ F) (V : (frozenCell z).Valid n r 0)
    (test : ∀ i : Fin (n+1), min i.val (if i.val = m then r-1 else r) +
      3 * (frozenCell z).val ∅ i.val ≤ i.val) :
    F ⊆ (segment n m).powersetCard r := by
  intro a ha
  have u := G.uniform _ ha
  apply mem_powersetCard.mpr
  refine ⟨?_,u⟩
  rw [← occ_subset]
  apply le_antisymm (occ_cap a m)
  by_contra! h
  apply G.no4 ha mem mem mem
  intro t ht
  have H := test ⟨t,Nat.lt_succ_iff.mpr ht⟩
  have hc : occ (face n z) t = (frozenCell z).val ∅ t := V.occ_eq ∅ t ht
  rw [hc]
  have low : occ a t ≤ min t (if t=m then r-1 else r) := by
    refine le_min (occ_bound _ ht) ?_
    split
    · next eq => subst t; omega
    · exact (occ_cap a t).trans u.le
  change min t (if t=m then r-1 else r) + 3*(frozenCell z).val ∅ t ≤ t at H
  omega

def clique (n r : ℕ) := (segment n (4*r-1)).powersetCard r

lemma clique_size (hn : 4*r-1 ≤ n) :
    (clique n r).card = (4*r-1).choose r := by
  rw [clique,card_powersetCard,segment_count hn]

lemma clique_ok (hr : 2 ≤ r) (hn : 4*r-1 ≤ n) :
    Legal (clique n r) r ∧ LargeCover (clique n r) := by
  have h := segment_count hn
  let C := segment n (4*r-1)
  have size : C.card = 4*r-1 := h
  refine ⟨⟨fun _ ha => (mem_powersetCard.mp ha).2,?_⟩,?_⟩
  · rintro ⟨M,sub,Msz,dis⟩
    have sm : M.biUnion id ⊆ C := by
      intro x hx
      obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
      exact (mem_powersetCard.mp (sub ha)).1 hx
    have le := card_le_card sm
    have u : ∀ a ∈ M, (id a).card = r := fun _ ha =>
      (mem_powersetCard.mp (sub ha)).2
    rw [card_biUnion dis, sum_const_nat u, Msz, size] at le
    omega
  · intro U u cov
    have lo := le_card_sdiff U C
    obtain ⟨A,sub,sz⟩ := exists_subset_card_eq (show r ≤ (C \ U).card by omega)
    have am : A ∈ clique n r := mem_powersetCard.mpr
      ⟨fun _ hx => (mem_sdiff.mp (sub hx)).1,sz⟩
    exact cov A am (disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (sub hx)).2))

def NontrivialValue (n r b : ℕ) : Prop :=
  (∀ F : Family n, Legal F r → LargeCover F → F.card ≤ b) ∧
   ∃ F : Family n, Legal F r ∧ LargeCover F ∧ F.card = b

lemma clique_exact (hr : 2 ≤ r) (hn : 4*r-1 ≤ n) (hb : r+3 ≤ n)
    (h : ∀ F : Family n, Game F r → (outs F).Nonempty → F.card ≤ (4*r-1).choose r) :
    NontrivialValue n r ((4*r-1).choose r) := by
  have hh := clique_ok hr hn
  refine ⟨?_,clique n r,hh.1,hh.2,clique_size hn⟩
  intro F L C
  obtain ⟨H,sz,G,O⟩ := shifted_nontrivial hb (by omega) L C
  exact sz.trans (h H G O)

end Four
