import Completos

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {L E A B C D S U X Y : Edge n} {c i j x y : Fin n} {p : Edge n → Prop}

/-- A small set of special points that can be completed to a neighbour of A. -/
structure Starter (L : Edge n) (c : Fin n) (E : Edge n) (r : ℕ)
    (i j : Fin n) (A X : Edge n) : Prop where
  inside : X ⊆ insert c (L ∪ E)
  width : X.card ≤ r-1
  left : i ∉ X
  right : j ∉ X
  sep : Disjoint X A
  yes : test L c E (insert i X)
  no : ¬test L c E (insert j X)

lemma Starter.off (a : Starter L c E r i j A X) (d : Disjoint X B) :
    Disjoint X (banned i j A B) :=
  (banned_out a.left a.right a.sep.symm d.symm).symm

/-- Equal kernels give a path of length two. Disjoint ones give a path
    of length three. This includes the case of only two available points. -/
theorem Seeds.short_path (s : Seeds L c E r) (hn : 4*r+2 ≤ n) (il : i ∉ L)
    (same : Coherent (hybrid L c E r) r i j p)
    (v : Variable (hybrid L c E r) r i j A) (w : Variable (hybrid L c E r) r i j B)
    (a : Starter L c E r i j A X) (b : Starter L c E r i j B Y)
    (which : X = Y ∨ Disjoint X Y) : p A ↔ p B := by
  rcases which with rfl|d
  · exact s.neutral_bridge hn il same v w a.width (a.off b.sep) a.yes a.no
  obtain ⟨R,t,tr,ar,_⟩ := s.extend_variable hn v v a.width (a.off a.sep) a.yes a.no
  have yr : Disjoint Y R := disjoint_if_new d.symm b.inside tr.rest
  have conn := s.neutral_bridge hn il same w t b.width (b.off yr) b.yes b.no
  exact (s.neutral_step hn il same v t ar).trans conn.symm

lemma Seeds.singleton_c (s : Seeds L c E r) (ne : c ≠ j)
    (v : Variable (hybrid L c E r) r c j A) :
    ∃ x ∈ E, Starter L c E r c j A {x} := by
  obtain ⟨x,xe,xj,xa⟩ := v.spare
  obtain ⟨y,ya,ye⟩ := not_disjoint_iff.mp (v.for_c s)
  have yj : y ≠ j := fun h => v.right (h ▸ ya)
  have yx : y ≠ x := fun h => xa (h ▸ ya)
  have cx : c ≠ x := fun h => s.ce (h.symm ▸ xe)
  have xl := disjoint_left.mp s.el xe
  refine ⟨x,xe,⟨?_,?_,?_,?_,disjoint_singleton_left.mpr xa,?_,?_⟩⟩
  · exact singleton_subset_iff.mpr (mem_insert_of_mem (mem_union_right _ xe))
  · rw [card_singleton];have := s.rank;omega
  · simp [cx]
  · simp [xj.symm]
  · exact .inr (.inl ⟨mem_insert_self _ _,not_disjoint_iff.mpr
      ⟨x,mem_insert_of_mem (mem_singleton_self _),xe⟩⟩)
  · rintro (touch|⟨c0,_⟩|sub)
    · exact touch (by simp [disjoint_insert_left,v.jl,xl])
    · simp [ne,cx] at c0
    · simpa [yj,yx] using sub ye

theorem Seeds.link_c (s : Seeds L c E r) (hn : 4*r+2 ≤ n) (ne : c ≠ j) :
    Linked (hybrid L c E r) r c j := by
  intro p same A B v w
  obtain ⟨x,_,a⟩ := s.singleton_c ne v
  obtain ⟨y,_,b⟩ := s.singleton_c ne w
  apply s.short_path hn s.separate same v w a b
  by_cases eq : x=y
  · exact Or.inl (eq ▸ rfl)
  · exact Or.inr (by simp [eq])

#print axioms Seeds.short_path
#print axioms Seeds.link_c

end Four
