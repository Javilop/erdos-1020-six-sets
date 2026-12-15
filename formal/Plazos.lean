import SieteGrafo

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



/-- The deadline criterion in both directions. The original implementation
    uses the forward implication via schedule. Here even the sizes of the k
    sets need not coincide. -/
theorem deadline_iff (A : Fin k → Edge n) :
    (∀ t ≤ n, ∑ i, occ (A i) t ≤ t) ↔
    ∃ B : Fin k → Edge n, (∀ i, (B i).card = (A i).card) ∧
       (∀ i t, occ (A i) t ≤ occ (B i) t) ∧
       ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
  constructor
  · intro ok
    classical
    let f (z : Fin k × Fin n) : Fin n :=
      ⟨min (slot A z) z.2.val, lt_of_le_of_lt (min_le_right _ _) z.2.isLt⟩
    have hf : ∀ x ∈ jobs A, (f x).val = slot A x :=
      fun x hx => min_eq_left (slot_le ok hx)
    have ginj : Set.InjOn f ↑(jobs A) := by
      intro x hx y hy e
      have q := congrArg Fin.val e
      rw [hf x hx,hf y hy] at q
      rcases lt_trichotomy (key x) (key y) with l | l | l
      · exact ((ne_of_lt (slot_lt hx l)) q).elim
      · exact key_inj l
      · exact ((ne_of_lt (slot_lt hy l)) q.symm).elim
    let g (i : Fin k) (v : Fin n) := f (i,v)
    have inj (i : Fin k) : Set.InjOn (g i) ↑(A i) := by
      intro a ha b hb eq
      exact congrArg Prod.snd (ginj (x₁ := (i,a)) ((mem_jobs A _).mpr ha) (x₂ := (i,b)) ((mem_jobs A _).mpr hb) eq)
    let B (i : Fin k) := (A i).image (g i)
    have same (i : Fin k) : (B i).card = (A i).card := card_image_iff.mpr (inj i)
    have before (i : Fin k) (t : ℕ) : occ (A i) t ≤ occ (B i) t := by
      have sub : (cut (A i) t).image (g i) ⊆ cut (B i) t := by
        intro a ha
        obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
        obtain ⟨hb,hbt⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨mem_image_of_mem _ hb,lt_of_le_of_lt (min_le_right _ _) hbt⟩
      have bound := card_le_card sub
      rw [card_image_iff.mpr ((inj i).mono (show ↑(cut (A i) t) ⊆ (↑(A i) : Set (Fin n)) from filter_subset _ _))] at bound
      exact bound
    have separate {i j : Fin k} {a : Fin n} (h : a ∈ B i) (l : a ∈ B j) : i = j := by
      obtain ⟨b,hb,eb⟩ := mem_image.mp h
      obtain ⟨c,hc,ec⟩ := mem_image.mp l
      exact congrArg Prod.fst (ginj (x₁ := (i,b)) ((mem_jobs A _).mpr hb) (x₂ := (j,c)) ((mem_jobs A _).mpr hc) (eb.trans ec.symm))
    exact ⟨B,same,before,fun _ _ ne =>
      disjoint_left.mpr fun _ h h' => ne (separate h h')⟩
  · rintro ⟨B,_,before,dis⟩ t ht
    apply (sum_le_sum (s:=univ) (fun i _ => before i t)).trans
    have d : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
        (fun i => cut (B i) t) := by
      intro i _ j _ ne
      exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (dis i j ne)
    unfold occ
    rw [← card_biUnion d]
    refine le_trans (card_le_card ?_) (segment_count ht).le
    intro x h
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp h
    exact segment_mem.mpr (mem_filter.mp xi).2

lemma pair_orientation (H f b a : ℕ) (ha : a ≤ b) :
    (f + max a (b-a) ≤ H+1 ∧ 2*f+b ≤ H+2) ↔
    (f+a ≤ H+1 ∧ f+(b-a) ≤ H+1 ∧
      (f+a)+(f+(b-a)) ≤ H+2) := by omega

lemma paired_order (p q u v : ℕ) (hp : u ≤ 2) (hq : v ≤ 2)
    (lo : p ≤ q) (hi : p+u ≤ q+v) (common : Bool) :
    p + (if common then min u 1 else u-1) ≤ q + (if common then min v 1 else v-1) := by
  cases common <;> simp <;> omega

#print axioms deadline_iff
#print axioms pair_orientation
#print axioms paired_order

end Four
