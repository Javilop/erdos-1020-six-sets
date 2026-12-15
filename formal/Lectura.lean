import Candidatos

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



/-- Every triple misses some member. This literal predicate does not
    mention a choice of ordering, shifts or certificates. -/
def missesEach (F : Finset (Finset (Fin n))) : Prop :=
  ∀ C : Finset (Fin n), C.card = 3 → ∃ A ∈ F, Disjoint A C

lemma misses_iff (hn : 3 ≤ n) (F : Family n) : missesEach F ↔ LargeCover F := by
  constructor
  · intro hm
    by_contra hb
    obtain ⟨C,c,all⟩ := (large_iff hn).mp hb
    obtain ⟨A,a,d⟩ := hm C c
    exact all A a d
  · intro g C c
    have q := g C c.le
    unfold Hits at q
    push Not at q
    exact q

/-- The restricted problem in exactly the same extremal-number convention
    as the upstream ordinary problem. -/
noncomputable def coveredOut (n r : ℕ) :=
  Hypergraph.extremalNumber n r (fun H => ¬H.HasHypergraphMatching 4 ∧
    ∀ C : Finset (Fin n), C.card = 3 → ∃ A ∈ H, Disjoint A C)

lemma use_covered {b : ℕ} (hn : 3 ≤ n) (v : NontrivialValue n r b) :
    coveredOut n r = b := by
  classical
  suffices q : ∀ P : Family n → Prop,
      (∀ F, P F ↔ ¬F.HasHypergraphMatching 4 ∧ missesEach F) →
        Hypergraph.extremalNumber n r P = b from q _ (fun _ => Iff.rfl)
  intro P equiv
  unfold Hypergraph.extremalNumber
  apply le_antisymm
  · apply Finset.sup_le
    intro F hF
    obtain ⟨sub,p⟩ := mem_filter.mp hF
    obtain ⟨free,h⟩ := (equiv F).mp p
    exact v.1 F ⟨fun _ ha => (mem_powersetCard.mp ((mem_powerset.mp sub) ha)).2,free⟩
      ((misses_iff hn F).mp h)
  · obtain ⟨F,L,c,sz⟩ := v.2
    rw [← sz]
    apply Finset.le_sup (f:=Finset.card)
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun a ha =>
      mem_powersetCard.mpr ⟨subset_univ _,L.unif a ha⟩),(equiv F).mpr ⟨L.free,(misses_iff hn F).mpr c⟩⟩

/-- A direct form of the rank-six conclusion with no auxiliary family
    definitions in the right-hand side. -/
lemma rank_six_value (hn : 24 ≤ n) (v : Restricted n 6) :
    coveredOut n 6 =
      if n ≤ 25 then 100947 else n.choose 6 - (n-3).choose 6 + 1 - (n-9).choose 5 := by
  rw [use_covered (by omega) v.1,expected,hmBound,star]
  simp only [show (4:ℕ)*6+1 = 25 by decide,
    show Nat.choose (4*6-1) 6 = 100947 by decide +kernel]
  split <;> simp

lemma raw_complete {F : Family n} : CompleteType F r ↔
    ∃ U : Finset (Fin n), U.card = 4*r-1 ∧
      ∀ a : Finset (Fin n), a ∈ F ↔ a.card = r ∧ a ⊆ U := by
  constructor
  · rintro ⟨U,sz,rfl⟩
    exact ⟨U,sz,fun _ => mem_powersetCard.trans and_comm⟩
  · rintro ⟨U,sz,e⟩
    exact ⟨U,sz,Finset.ext (fun a => (e a).trans (and_comm.trans mem_powersetCard.symm))⟩

lemma raw_mixed {F : Family n} (hr : 4 ≤ r) : Mixed F r ↔
    ∃ (L : Finset (Fin n)) (c : Fin n) (E : Finset (Fin n)),
      L.card = 2 ∧ c ∉ L ∧ E.card = r ∧ Disjoint E (insert c L) ∧
      ∀ a : Finset (Fin n), a ∈ F ↔ a.card = r ∧
        (¬Disjoint a L ∨ (c ∈ a ∧ ¬Disjoint a E) ∨ a = E) := by
  have shape (L : Edge n) (c : Fin n) (E : Edge n) (e : E.card = r) (a : Edge n) :
      a ∈ hybrid L c E r ↔ a.card = r ∧
        (¬Disjoint a L ∨ (c ∈ a ∧ ¬Disjoint a E) ∨ a = E) := by
    rw [hybrid_mem,test]
    apply and_congr_right
    intro s
    have p : E ⊆ a ↔ a = E := ⟨fun h => (eq_of_subset_of_card_le h (by omega)).symm,
      fun h => h ▸ Subset.rfl⟩
    rw [p]
  constructor
  · rintro ⟨L,c,E,h,rfl⟩
    have e := h.size.resolve_right (fun x => by have := x.1;omega)
    exact ⟨L,c,E,h.two,h.separate,e,h.away,shape L c E e⟩
  · rintro ⟨L,c,E,l,d,e,q,t⟩
    exact ⟨L,c,E,⟨l,d,q,by omega,Or.inl e⟩,Finset.ext fun a =>
      (t a).trans (shape L c E e a).symm⟩

/-- With all points labelled, no structural assumption on the input. -/
lemma literal_rank_six (hn : 24 ≤ n) (v : Restricted n 6) (F : Finset (Finset (Fin n))) :
    ((∀ a ∈ F, (a : Finset (Fin n)).card = 6) ∧ ¬F.HasHypergraphMatching 4 ∧
      (∀ C : Finset (Fin n), C.card = 3 → ∃ a ∈ F, Disjoint a C) ∧ F.card = coveredOut n 6) ↔
    if n ≤ 25 then
      ∃ U : Finset (Fin n), U.card = 23 ∧
        ∀ a : Finset (Fin n), a ∈ F ↔ a.card = 6 ∧ a ⊆ U
    else
      ∃ (L : Finset (Fin n)) (c : Fin n) (E : Finset (Fin n)),
        L.card = 2 ∧ c ∉ L ∧ E.card = 6 ∧ Disjoint E (insert c L) ∧
        ∀ a : Finset (Fin n), a ∈ F ↔ a.card = 6 ∧
          (¬Disjoint a L ∨ (c ∈ a ∧ ¬Disjoint a E) ∨ a = E) := by
  rw [use_covered (by omega) v.1]
  have z : ((∀ a ∈ F, a.card = 6) ∧ ¬F.HasHypergraphMatching 4 ∧
      (∀ C : Finset (Fin n), C.card = 3 → ∃ a ∈ F, Disjoint a C) ∧ F.card = expected n 6) ↔
      Models F 6 := by
    rw [← v.2 F]
    exact ⟨fun t => ⟨⟨t.1,t.2.1⟩,(misses_iff (by omega) F).mp t.2.2.1,t.2.2.2⟩,
      fun t => ⟨t.1.unif,t.1.free,(misses_iff (by omega) F).mpr t.2.1,t.2.2⟩⟩
  rw [z,Models,if_neg (show ¬((6=3 ∧ n≤15) ∨ (6=4 ∧ n≤19) ∨ (6=5 ∧ n≤22)) by omega)]
  by_cases q : n ≤ 25
  · rw [if_pos q,if_pos q]
    exact raw_complete
  · rw [if_neg q,if_neg q]
    exact raw_mixed (by decide)

#print axioms use_covered
#print axioms rank_six_value
#print axioms literal_rank_six

end Four
