import ColaCuenta

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

def band4 (n : ℕ) := segment n (n-1) \ segment n (n-5)

lemma band4_card (h : 5 ≤ n) : (band4 n).card = 4 := by
  have sub : segment n (n-5) ⊆ segment n (n-1) :=
    fun _ g => segment_mem.mpr (lt_of_lt_of_le (segment_mem.mp g) (by omega))
  rw [band4,card_sdiff_of_subset sub,segment_count (by omega),segment_count (by omega)]
  omega

def interiorLayer (i : Fin n) (r : ℕ) := ((univ : Edge n).erase i).powersetCard r
def throughLayer (i : Fin n) (r : ℕ) := (layer n r).filter (i ∈ ·)

lemma mem_core : A ∈ interiorLayer i r ↔ A.card = r ∧ i ∉ A := by
  rw [interiorLayer,mem_powersetCard]
  exact ⟨fun h => ⟨h.2,fun hi => notMem_erase i _ (h.1 hi)⟩,
    fun h => ⟨fun _ ha => mem_erase.mpr ⟨fun e => h.2 (e ▸ ha),mem_univ _⟩,h.1⟩⟩

lemma mem_rim : Z ∈ throughLayer i r ↔ Z.card = r ∧ i ∈ Z := by
  simp [throughLayer,layer]

/-- At every regular set, reserve a point from the block of four
    immediately before the final point. The other r-2 points can be
    selected by the ballot recurrence in the remaining 3r-2 slots. -/
theorem anchored_count (hr : 3 ≤ r) (hn : 4*r = n) (hi : i.val+1 = n)
    (a : A ∈ interiorLayer i r) (regular : ¬ band4 n ⊆ A) :
    ballot (3*r-2) (r-2) ≤
      ((throughLayer i r).filter (fun Z => Disjoint A Z ∧ quiet Z)).card := by
  obtain ⟨j,hj,out⟩ := not_subset.mp regular
  obtain ⟨b,c⟩ := mem_sdiff.mp hj
  have early := segment_mem.mp b
  have late : n-5 ≤ j.val := le_of_not_gt (fun h => c (segment_mem.mpr h))
  have ij : i ≠ j := by intro e; subst j; omega
  obtain ⟨sa,ia⟩ := mem_core.mp a
  let W := (univ : Edge n) \ insert i (insert j A)
  have size : W.card = 3*r-2 := by
    rw [show W = _ from rfl,card_sdiff_of_subset (subset_univ _),card_univ,
      Fintype.card_fin,card_insert_of_notMem (by simp [ij,ia]),
      card_insert_of_notMem out,sa]
    omega
  let H := quietLayer W (r-2)
  have count : ballot (3*r-2) (r-2) ≤ H.card := by
    have := quiet_count W (r-2)
    rwa [size] at this
  have away {B} (f : B ∈ H) : i ∉ B ∧ j ∉ B ∧ Disjoint A B := by
    have no := fun {y} (h : y ∈ B) => (mem_sdiff.mp ((in_quiet.mp f).1 h)).2
    exact ⟨fun u => no u (mem_insert_self _ _),
      fun u => no u (mem_insert_of_mem (mem_insert_self _ _)),
      disjoint_left.mpr fun _ h u => no u (mem_insert_of_mem (mem_insert_of_mem h))⟩
  apply count.trans
  refine card_le_card_of_injOn (fun B => insert i (insert j B)) ?_ ?_
  · intro B h
    obtain ⟨bi,bj,ds⟩ := away h
    obtain ⟨_,sb,q⟩ := in_quiet.mp h
    have ni : i ∉ insert j B := by simp [ij,bi]
    have t : (insert j B).card = r-1 := (card_insert_of_notMem bj).trans (by omega)
    refine mem_filter.mpr ⟨mem_rim.mpr ⟨(card_insert_of_notMem ni).trans (by omega),
      mem_insert_self _ _⟩,disjoint_insert_right.mpr ⟨ia,disjoint_insert_right.mpr ⟨out,ds⟩⟩,?_⟩
    exact (q.adjoin (i:=j) (by omega)).adjoin (by omega)
  · intro B h C u e
    obtain ⟨bi,bj,_⟩ := away h
    obtain ⟨ci,cj,_⟩ := away u
    have w := congrArg (fun T : Edge n => (T.erase i).erase j) e
    simpa only [erase_insert (show i ∉ insert j B by simp [ij,bi]),erase_insert bj,
      erase_insert (show i ∉ insert j C by simp [ij,ci]),erase_insert cj] using w

#print axioms Four.LP.anchored_count

end LP

end Four
