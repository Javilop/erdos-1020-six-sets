import TiposHM

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {L E A B C D S U X Y : Edge n} {c i j x y : Fin n} {p : Edge n → Prop}

structure Trace (L : Edge n) (c : Fin n) (E X R : Edge n) : Prop where
  inc : X ⊆ R
  rest : ∀ z ∈ insert c (L ∪ E), z ∈ R → z ∈ X

lemma Trace.touch {R : Edge n} (t : Trace L c E X R)
    (x : test L c E (insert i X)) : test L c E (insert i R) := by
  apply test_mono x
  exact fun _ _ h => insert_subset_insert i t.inc h

lemma Trace.miss {R : Edge n} (t : Trace L c E X R)
    (x : ¬test L c E (insert j X)) : ¬test L c E (insert j R) := by
  intro h
  apply x
  apply test_mono h
  intro z hz m
  rcases mem_insert.mp m with rfl|a
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (t.rest z hz a)

lemma Trace.e_part {R : Edge n} (t : Trace L c E X R) :
    ∀ z ∈ E, z ∈ R → z ∈ X :=
  fun _ e => t.rest _ (mem_insert_of_mem (mem_union_right _ e))

lemma Trace.no_e {R : Edge n} (t : Trace L c E X R)
    (d : Disjoint X E) : Disjoint R E :=
  disjoint_left.mpr fun x a b => disjoint_left.mp d (t.e_part x b a) b

lemma Trace.no_c {R : Edge n} (t : Trace L c E X R)
    (d : c ∉ X) : c ∉ R :=
  fun a => d (t.rest c (mem_insert_self _ _) a)

lemma Seeds.extend_variable (s : Seeds L c E r) (hn : 4*r+2 ≤ n)
    (v : Variable (hybrid L c E r) r i j A) (w : Variable (hybrid L c E r) r i j B)
    (size : X.card ≤ r-1) (dis : Disjoint X (banned i j A B))
    (yes : test L c E (insert i X)) (no : ¬test L c E (insert j X)) :
    ∃ R, Variable (hybrid L c E r) r i j R ∧ Trace L c E X R ∧
      Disjoint A R ∧ Disjoint B R := by
  let S := insert c (L ∪ E)
  let U := banned i j A B
  have cap : r-1 + (U ∪ S).card ≤ n := by
    have := s.two;have := s.ele;have := s.rank
    have := card_union_le L E
    have z : S.card ≤ _ := card_insert_le c _
    have x : U.card ≤ 2*r := ban_card v w
    have := card_union_le U S
    omega
  obtain ⟨R,sz,inc,keep⟩ := fill_avoiding size cap
  have t : Trace L c E X R :=
    ⟨inc,fun _ e => keep _ (mem_union_right _ e)⟩
  have d : Disjoint U R := disjoint_if_new dis.symm subset_union_left keep
  have ir := disjoint_left.mp d (show i ∈ U from mem_insert_self _ _)
  have jr := disjoint_left.mp d (show j ∈ U from mem_insert_of_mem (mem_insert_self _ _))
  have sub : A ∪ B ⊆ U := (subset_insert _ _).trans (subset_insert _ _)
  have h : R.card+1=r := by have := s.rank;omega
  exact ⟨R,⟨h,ir,jr,hybrid_mem.mpr ⟨(card_insert_of_notMem ir).trans h,t.touch yes⟩,
    fun m => t.miss no (hybrid_mem.mp m).2⟩,t,d.mono_left (subset_union_left.trans sub),
    d.mono_left (subset_union_right.trans sub)⟩

lemma one_fails (s : Seeds L c E r) (jl : j ∉ L) :
    ¬ test L c E (insert j (∅ : Edge n)) := by
  obtain ⟨x,xe,ne⟩ := s.another j
  rintro (touch|⟨cm,hit⟩|sub)
  · exact touch (by simp [jl])
  · have eq : c=j := by simpa using cm
    exact hit (by rw [← eq];simp [s.ce])
  · simpa [ne] using sub xe

lemma side_pair (s : Seeds L c E r)
    (v : Variable (hybrid L c E r) r i j A) :
    ∃ Y : Edge n, Y.card ≤ r ∧ Disjoint Y L ∧ Y ⊆ insert c E ∧
      Disjoint Y (insert j A) ∧ (∀ Z : Edge n, Y ⊆ Z → test L c E Z) := by
  by_cases ca : c ∈ insert j A
  · exact ⟨E,s.ele,s.el,subset_insert _ _,(v.no_pair ca).symm,
      fun _ sub => .inr (.inr sub)⟩
  obtain ⟨x,xe,xj,xa⟩ := v.spare
  refine ⟨{c,x},?_,?_,?_,?_,?_⟩
  · have h := card_insert_le c ({x} : Edge n)
    rw [card_singleton] at h
    have := s.rank;omega
  · simp [disjoint_insert_left,s.separate,disjoint_left.mp s.el xe]
  · exact insert_subset (mem_insert_self _ _)
      (singleton_subset_iff.mpr (mem_insert_of_mem xe))
  · exact disjoint_insert_left.mpr ⟨ca,disjoint_singleton_left.mpr (by simp [xj,xa])⟩
  · intro Z h
    exact Or.inr (Or.inl ⟨h (mem_insert_self _ _),fun d =>
      disjoint_left.mp d (h (by simp)) xe⟩)

#print axioms Seeds.extend_variable
#print axioms side_pair

end Four
