import Bandejas

open Finset Erdos1020Proof
namespace Four.Next
variable {n t r k : ℕ} {K : Edge n} {F : Family n}
set_option maxHeartbeats 1300000
set_option Elab.async false

namespace Chart
variable (d : Chart K t) {E A B : Edge n} {x y : Fin n}

lemma regular (cap : 3*r ≤ t) (cut : E ⊆ K) (bl : Blocks F E) :
    t.choose r ≤ ∑ i, (d.holes F ∅ r i).card := by
  apply three_lists _ (d.hcard _ _ _) cap
  intro a sz ds
  have b := bl (fun i => d.petal i (a i))
    (fun i => Disjoint.mono_left cut (d.dk i _)) (fun i j ne => d.petals ne (ds _ _ ne))
  obtain ⟨i,hi⟩ := not_forall.mp b
  exact ⟨i,d.hmem.mpr ⟨sz i,by simpa only [empty_union] using hi⟩⟩

lemma mixed (k : ℕ) (cut : E ⊆ K) (bl : Blocks F E)
    (hx : x ∈ K) (nx : x ∉ E) :
    MixedBlock k (d.holes F ∅ (k+1)) (d.holes F {x} k) := by
  intro a ha ds j w sub sz
  classical
  let v (i : Fin 3) := if i=j then w else a i
  have sub' (i) : v i ⊆ a i := by
    unfold v
    split
    · next eq => subst i; exact sub
    · exact Subset.rfl
  let b (i : Fin 3) := if i=j then insert x (d.petal i (v i)) else d.petal i (v i)
  have no (i) : Disjoint E (b i) := by
    have dn := Disjoint.mono_left cut (d.dk i (v i))
    unfold b
    split
    · exact disjoint_insert_right.mpr ⟨nx,dn⟩
    · exact dn
  have ps (i l) (ne : i ≠ l) : Disjoint (b i) (b l) := by
    have h := d.petals ne (Disjoint.mono (sub' i) (sub' l) (ds i l ne))
    have skip (u) : x ∉ d.petal u (v u) := disjoint_left.mp (d.dk _ _) hx
    unfold b
    split
    · next he =>
      rw [if_neg (show l ≠ j from he ▸ ne.symm)]
      exact disjoint_insert_left.mpr ⟨skip _,h⟩
    · split
      · exact disjoint_insert_right.mpr ⟨skip _,h⟩
      · exact h
  obtain ⟨i,hi⟩ := not_forall.mp (bl b no ps)
  by_cases eq : i = j
  · subst i
    exact .inl (d.hmem.mpr ⟨sz,by simpa [b,v] using hi⟩)
  · exact .inr ⟨i,eq,d.hmem.mpr ⟨ha i,by simpa [b,v,eq] using hi⟩⟩

include d in
theorem two_points (cap : 3*(k+1) ≤ t) (cut : A ⊆ K) (cut' : B ⊆ K)
    (hl : Blocks F A) (hr : Blocks F B) (hx : x ∈ K) (hy : y ∈ K)
    (nx : x ∉ A) (ny : y ∉ B) (ne : x ≠ y) :
    twoLoss t k ≤ (meetFamily (segment n 3) (k+2) \ F).card := by
  have h := d.regular cap cut hl
  have hu := weighted_lists _ _ (d.mixed k cut hl hx nx)
    (d.hcard _ _ _) (d.hcard _ _ _) cap
  have hv := weighted_lists _ _ (d.mixed k cut' hr hy ny)
    (d.hcard _ _ _) (d.hcard _ _ _) cap
  have lower := combine_two (Nat.choose_pos (by omega)) (long_lists cap) h hu hv
  have p : (∅ : Edge n) ⊆ K := empty_subset _
  have q := singleton_subset_iff.mpr hx
  have s := singleton_subset_iff.mpr hy
  rw [← d.gcard p,← d.gcard q,← d.gcard s] at lower
  have e := d.gsep p q (by simp) F (k+1) k
  have f := d.gsep p s (by simp) F (k+1) k
  have g := d.gsep q s (by simpa using ne) F k k
  have inc := union_subset
    (union_subset (d.gsub p F (r:=k+1) (k:=k+2) (by simp))
      (d.gsub q F (r:=k) (k:=k+2) (by rw [card_singleton]; omega)))
    (d.gsub s F (r:=k) (k:=k+2) (by rw [card_singleton]; omega))
  have card := card_le_card inc
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨f,g⟩),card_union_of_disjoint e] at card
  exact lower.trans card

end Chart

theorem double_holes {A B : Edge n} (da : Disjoint A (segment n 3))
    (db : Disjoint B (segment n 3)) (h : A.card = B.card) (ne : A ≠ B)
    (sz : (A ∪ B).card + 3 + t = n) (cap : 3*(k+1) ≤ t)
    (a : Blocks F A) (b : Blocks F B) :
    twoLoss t k ≤ (meetFamily (segment n 3) (k+2) \ F).card := by
  have hn : 3 ≤ n := by omega
  let K := A ∪ B
  have d : Disjoint K (segment n 3) := disjoint_union_left.mpr ⟨da,db⟩
  let T := (univ : Edge n) \ (K ∪ segment n 3)
  have size : T.card = t := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),
      card_union_of_disjoint d,segment_count hn,card_univ,Fintype.card_fin]
    change K.card + 3 + t = n at sz
    omega
  let e := (equivFinOfCardEq size).symm
  let c (i : Fin 3) : Fin n := ⟨i.val,i.isLt.trans_le hn⟩
  let grid : Chart K t := {
    c := ⟨c,fun _ _ h0 => Fin.ext (congrArg (fun x : Fin n => x.val) h0)⟩
    f := ⟨fun i => (e i).val,fun _ _ h0 => e.injective (Subtype.ext h0)⟩
    cm := fun i => segment_mem.mpr i.isLt
    dis := d
    out := fun i => (mem_sdiff.mp (e i).property).2 }
  obtain ⟨x,hx,nx⟩ := not_subset.mp
    (show ¬ B ⊆ A from fun s => ne (eq_of_subset_of_card_le s h.le).symm)
  obtain ⟨y,hy,ny⟩ := not_subset.mp
    (show ¬ A ⊆ B from fun s => ne (eq_of_subset_of_card_le s h.ge))
  exact grid.two_points cap subset_union_left subset_union_right a b
    (mem_union_right _ hx) (mem_union_left _ hy) nx ny (fun e0 => nx (e0 ▸ hy))

#print axioms double_holes
end Four.Next
