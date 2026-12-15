import Lectura
import Particiones

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {F : Family n} {a : Edge n}

/-- A uniform family without four disjoint edges omits at least one edge
    whenever there is room for four. -/
lemma Legal.some_missing (L : Legal F r) (hr : 0 < r) (hn : 4*r ≤ n) :
    ∃ a : Edge n, a.card = r ∧ a ∉ F := by
  by_contra! all
  have pick (U : Edge n) (room : U.card ≤ 3*r) :
      ∃ V : Edge n, Disjoint V U ∧ V.card = r := by
    obtain ⟨B,_,d,s⟩ := grow (r:=r) (A:=∅) (U:=U)
      (by simp) (by simp) (by omega)
    exact ⟨B,d,s⟩
  obtain ⟨a,_,sa⟩ := pick ∅ (by simp)
  obtain ⟨b,ba,sb⟩ := pick a (by omega)
  have size := card_union_le a b
  obtain ⟨c,cc,sc⟩ := pick (a ∪ b) (by omega)
  have size' := card_union_le (a ∪ b) c
  obtain ⟨d,dd,sd⟩ := pick (a ∪ b ∪ c) (by omega)
  obtain ⟨ca,cb⟩ := disjoint_union_right.mp cc
  obtain ⟨dab,dc⟩ := disjoint_union_right.mp dd
  obtain ⟨da,db⟩ := disjoint_union_right.mp dab
  exact no_four_members L hr (all a sa) (all b sb) (all c sc) (all d sd)
    ba.symm ca.symm da.symm cb.symm db.symm dc.symm

/-- Each absent edge of an inclusion-maximal family is blocked by a
    matching of three members which are disjoint from that edge. -/
theorem blockers (L : Legal F r)
    (maxi : ∀ G : Family n, F ⊆ G → Legal G r → G.card ≤ F.card)
    (sa : a.card = r) (out : a ∉ F) :
    ∃ M ⊆ F, M.card = 3 ∧ (M : Set (Edge n)).Pairwise Disjoint ∧
      ∀ b ∈ M, Disjoint b a := by
  have h : HasMatching (insert a F) 4 := by
    by_contra no
    have U : ∀ b ∈ insert a F, b.card = r := by
      intro b hb
      rcases mem_insert.mp hb with rfl | h
      · exact sa
      · exact L.unif b h
    have u := maxi _ (subset_insert _ _) ⟨U,no⟩
    rw [card_insert_of_notMem out] at u
    omega
  obtain ⟨N,sub,sz,dis⟩ := h
  have ax : a ∈ N := by
    by_contra no
    exact L.free ⟨N,fun b hb => (mem_insert.mp (sub hb)).resolve_left
      (fun e => no (e ▸ hb)),sz,dis⟩
  refine ⟨N.erase a,?_,?_,?_,?_⟩
  · intro b hb
    obtain ⟨ne,q⟩ := mem_erase.mp hb
    exact (mem_insert.mp (sub q)).resolve_left ne
  · rw [card_erase_of_mem ax,sz]
  · intro b hb c hc ne
    exact dis (mem_erase.mp hb).2 (mem_erase.mp hc).2 ne
  · intro b hb
    exact dis (mem_erase.mp hb).2 ax (mem_erase.mp hb).1

lemma Legal.three (L : Legal F r) (hr : 0 < r) (hn : 4*r ≤ n)
    (maxi : ∀ G : Family n, F ⊆ G → Legal G r → G.card ≤ F.card) :
    F.HasHypergraphMatching 3 := by
  obtain ⟨a,sa,ha⟩ := L.some_missing hr hn
  obtain ⟨M,sub,sz,dis,_⟩ := blockers L maxi sa ha
  exact ⟨M,sub,sz,dis⟩

lemma restricted_three {b : ℕ} (hr : 0 < r) (hn : 4*r ≤ n)
    (value : NontrivialValue n r b) (L : Legal F r) (c : LargeCover F) (e : F.card = b) :
    F.HasHypergraphMatching 3 := by
  refine L.three hr hn ?_
  intro G sub g
  rw [e]
  apply value.1 G g
  exact fun C s cover => c C s (fun a ha => cover a (sub ha))

/-- The extra three-matching is imposed explicitly, as in the original
    statement of Frankl and Kupavskii (Conjecture 3 with s = 3). -/
noncomputable def exactlyThree (n r : ℕ) :=
  Hypergraph.extremalNumber n r (fun H => H.HasHypergraphMatching 3 ∧
    ¬H.HasHypergraphMatching 4 ∧
    ∀ C : Finset (Fin n), C.card = 3 → ∃ A ∈ H, Disjoint A C)

theorem exact_matching_number {b : ℕ} (hr : 0 < r) (hn : 4*r ≤ n)
    (value : NontrivialValue n r b) : exactlyThree n r = b := by
  classical
  have num : 3 ≤ n := by omega
  suffices q : ∀ P : Family n → Prop,
      (∀ F, P F ↔ F.HasHypergraphMatching 3 ∧ ¬F.HasHypergraphMatching 4 ∧ missesEach F) →
        Hypergraph.extremalNumber n r P = b from q _ (fun _ => Iff.rfl)
  intro P equiv
  unfold Hypergraph.extremalNumber
  apply le_antisymm
  · apply Finset.sup_le
    intro G hG
    obtain ⟨sub,p⟩ := mem_filter.mp hG
    obtain ⟨_,free,h⟩ := (equiv G).mp p
    exact value.1 G ⟨fun _ ha => (mem_powersetCard.mp ((mem_powerset.mp sub) ha)).2,free⟩
      ((misses_iff num G).mp h)
  · obtain ⟨G,L,c,sz⟩ := value.2
    have pos := restricted_three hr hn value L c sz
    rw [← sz]
    apply Finset.le_sup (f:=Finset.card)
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun a ha =>
      mem_powersetCard.mpr ⟨subset_univ _,L.unif a ha⟩),(equiv G).mpr
        ⟨pos,L.free,(misses_iff num G).mpr c⟩⟩

#print axioms blockers
#print axioms restricted_three
#print axioms exact_matching_number


/-- Requiring a matching of size three leaves *all* maximizers unchanged. -/
theorem models_three (hr : 3 ≤ r) (hn : 4*r ≤ n) (v : Restricted n r) (F : Family n) :
    ((∀ a ∈ F, a.card = r) ∧ F.HasHypergraphMatching 3 ∧ ¬F.HasHypergraphMatching 4 ∧
       missesEach F ∧ F.card = exactlyThree n r) ↔ Models F r := by
  rw [← v.2 F,exact_matching_number (by omega) hn v.1,misses_iff (by omega)]
  constructor
  · rintro ⟨u,_,d,c,h⟩
    exact ⟨⟨u,d⟩,c,h⟩
  · rintro ⟨L,c,h⟩
    exact ⟨L.unif,restricted_three (by omega) hn v.1 L c h,L.free,c,h⟩

#print axioms models_three

end Four
