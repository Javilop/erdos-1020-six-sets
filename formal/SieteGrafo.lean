import SieteTipos

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {M F : Family n} {U A B C S : Edge n} {i j : Fin n}

lemma pair_seven (hr : 2 ≤ r) (hn : 4*r ≤ n) (sz : S.card = 7)
    (rule : ∀ a : Edge n, a ∈ M ↔ a.card = r ∧ 2 ≤ (a ∩ S).card)
    (v : Variable M r i j A) (w : Variable M r i j B) :
    PairOff M (banned i j A B) := by
  let U := banned i j A B
  have fresh : 4 ≤ (S \ U).card := fresh_special sz rule v w
  obtain ⟨X,x,a⟩ := exists_subset_card_eq (show 2 ≤ (S \ U).card by omega)
  obtain ⟨Y,y,b⟩ := exists_subset_card_eq (show 2 ≤ ((S \ U) \ X).card by
    have := le_card_sdiff X (S \ U);omega)
  have ys := y.trans (sdiff_subset : (S \ U) \ X ⊆ S \ U)
  have hit {D : Edge n} (d : D ⊆ S \ U) (t : D.card = 2)
      (Z : Edge n) (z : Z.card = r) (inc : D ⊆ Z) : Z ∈ M := by
    exact (rule _).mpr ⟨z,t.ge.trans (card_le_card (subset_inter inc (d.trans sdiff_subset)))⟩
  have cap : U.card ≤ 2*r := ban_card v w
  exact complete_pair (r:=r) (U:=U) (by omega) (a.le.trans hr) (b.le.trans hr)
    (Disjoint.mono_right x sdiff_disjoint.symm) (Disjoint.mono_right ys sdiff_disjoint.symm)
    (Disjoint.mono_right y sdiff_disjoint.symm) (hit x a) (hit ys b)

lemma bridge_seven (hr : 2 ≤ r) (hn : 3*r+5 ≤ n) (sz : S.card = 7)
    (rule : ∀ a : Edge n, a ∈ M ↔ a.card = r ∧ 2 ≤ (a ∩ S).card)
    (v : Variable M r i j A) (w : Variable M r i j B) :
    ∃ R, Variable M r i j R ∧ Disjoint A R ∧ Disjoint B R := by
  let U := banned i j A B
  have fresh : 4 ≤ (S \ U).card := fresh_special sz rule v w
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S \ U).card by omega)
  obtain ⟨xs,xu⟩ := mem_sdiff.mp hx
  obtain ⟨ispec,js,_⟩ := var_seven rule v
  have join : U.card ≤ 2*r := ban_card v w
  have cap : r-1+(U ∪ S).card ≤ n := by
    have inter : 0 < (U ∩ S).card :=
      card_pos.mpr ⟨i,mem_inter.mpr ⟨mem_insert_self _ _,ispec⟩⟩
    have := card_union_add_card_inter U S
    omega
  obtain ⟨R,c,inc,h⟩ := fill_avoiding (X:={x}) (by rw [card_singleton];omega) cap
  have d : Disjoint U R :=
    disjoint_if_new (by simpa using xu) subset_union_left h
  have eq : R ∩ S = {x} := by
    exact Subset.antisymm (fun _ z =>
      h _ (mem_union_right _ (mem_inter.mp z).2) (mem_inter.mp z).1)
      (subset_inter inc (singleton_subset_iff.mpr xs))
  have ir := disjoint_left.mp d (show i ∈ U from mem_insert_self _ _)
  have jr := disjoint_left.mp d (show j ∈ U from mem_insert_of_mem (mem_insert_self _ _))
  have sub : A ∪ B ⊆ U := (subset_insert _ _).trans (subset_insert _ _)
  refine ⟨R,⟨by omega,ir,jr,?_,?_⟩,d.mono_left (subset_union_left.trans sub),
    d.mono_left (subset_union_right.trans sub)⟩
  · rw [rule,card_insert_of_notMem ir,insert_inter_count ir,eq,if_pos ispec,card_singleton]
    omega
  · rw [rule,insert_inter_count jr,eq,if_neg js,card_singleton]
    omega

theorem TwoOfSeven.linked (hr : 2 ≤ r) (hn : 4*r ≤ n) (large : 3*r+5 ≤ n)
    (h : TwoOfSeven M r) (i j : Fin n) : Linked M r i j := by
  obtain ⟨S,sz,rule⟩ := h
  intro p same A B v w
  obtain ⟨R,t,ar,br⟩ := bridge_seven hr large sz rule v w
  exact (same v t ar (pair_seven hr hn sz rule v t)).trans
    (same w t br (pair_seven hr hn sz rule w t)).symm

lemma Game.has_core (hn : r+3 ≤ n) (G : Game F r)
    (out : (outs F).Nonempty) : Core F r := by
  obtain ⟨A,hA⟩ := out
  obtain ⟨ha,zero⟩ := mem_filter.mp hA
  have a := G.uniform _ ha
  intro B hB
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hB
  apply move_earlier G.sh A B ha (a.trans sz.symm)
  intro t ht
  rw [occ,occ,cut_is B]
  by_cases sm : t ≤ r+3
  · have u : segment n t ⊆ segment n (r+3) :=
      fun _ h => segment_mem.mpr ((segment_mem.mp h).trans_le sm)
    have h := card_le_card (union_subset sub u)
    have k := card_union_add_card_inter B (segment n t)
    rw [segment_count hn] at h
    rw [segment_count ht] at k
    apply (prefix_limit zero ht).trans
    omega
  · have u : B ⊆ segment n t :=
      fun _ h => segment_mem.mpr ((segment_mem.mp (sub h)).trans (by omega))
    rw [inter_eq_left.mpr u,sz]
    exact (occ_cap A t).trans a.le

theorem classify_seven {b : ℕ} (hr : 2 ≤ r) (hn : 4*r ≤ n) (large : 3*r+5 ≤ n)
    (v : NontrivialValue n r b) (sz : (seven n r).card = b)
    (only : ∀ G : Family n, Game G r → (outs G).Nonempty → G.card = b → G = seven n r)
    (L : Legal F r) (C : LargeCover F) :
    F.card = b ↔ TwoOfSeven F r := by
  constructor
  · intro eq
    refine transfer_equality (P:=fun H => TwoOfSeven H r) (by omega) (by omega) v
      (fun _ σ t => t.restore σ) (fun _ h i j _ => h.linked hr hn large i j) ?_ L C eq.ge
    intro G g o lo
    rw [only G g o ((v.1 G ⟨g.uniform,g.free⟩
      ((g.has_core (by omega) o).large (by omega))).antisymm lo)]
    exact seven_type (by omega)
  · intro t
    obtain ⟨σ,eq⟩ := t.standard (by omega)
    rw [← rename_size σ,eq,sz]

#print axioms TwoOfSeven.linked
#print axioms classify_seven

end Four
