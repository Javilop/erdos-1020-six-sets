import Caminos

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {L E A B C D S U X Y : Edge n} {c i j x y : Fin n} {p : Edge n → Prop}

lemma Seeds.start_e (s : Seeds L c E r) (ne : i ≠ j) (ie : i ∈ E)
    (v : Variable (hybrid L c E r) r i j A) :
    ∃ X, (X = {c} ∨ X = E.erase i) ∧ Starter L c E r i j A X := by
  obtain ⟨je,jc,h⟩ := v.for_e s ie
  have ic : i ≠ c := fun eq => s.ce (eq ▸ ie)
  have jl := v.jl
  have hr := s.rank
  rcases h with sub|⟨ca,d⟩
  · obtain ⟨x,xe,xn⟩ := s.another i
    have xa := sub (mem_erase.mpr ⟨xn,xe⟩)
    have ca : c ∉ A := fun m => disjoint_left.mp (v.no_pair (mem_insert_of_mem m))
      (mem_insert_of_mem xa) xe
    refine ⟨{c},.inl rfl,⟨singleton_subset_iff.mpr (mem_insert_self _ _),
      by rw [card_singleton];omega,by simp [ic],by simp [jc],
      disjoint_singleton_left.mpr ca,?_,?_⟩⟩
    · exact .inr (.inl ⟨by simp,not_disjoint_iff.mpr ⟨i,mem_insert_self _ _,ie⟩⟩)
    · rintro (touch|⟨_,hit⟩|inc)
      · exact touch (by simp [disjoint_insert_left,jl,s.separate])
      · exact hit (by simp [disjoint_insert_left,je,s.ce])
      · simpa [ne,ic] using inc ie
  · refine ⟨E.erase i,.inr rfl,⟨?_,?_,notMem_erase _ _,
      fun h => je (mem_of_mem_erase h),d.symm.mono_left (erase_subset _ _),?_,?_⟩⟩
    · exact fun _ h => mem_insert_of_mem (mem_union_right _ (mem_of_mem_erase h))
    · rw [card_erase_of_mem ie];have := s.ele;omega
    · exact .inr (.inr (by rw [insert_erase ie]))
    · rintro (touch|⟨cm,_⟩|inc)
      · exact touch (disjoint_insert_left.mpr ⟨jl,s.el.mono_left (erase_subset _ _)⟩)
      · exact s.ce (mem_of_mem_erase ((mem_insert.mp cm).resolve_left jc.symm))
      · exact notMem_erase _ _ ((mem_insert.mp (inc ie)).resolve_left ne)

theorem Seeds.link_e (s : Seeds L c E r) (hn : 4*r+2 ≤ n) (ne : i ≠ j)
    (ie : i ∈ E) : Linked (hybrid L c E r) r i j := by
  intro p same A B v w
  have il := disjoint_left.mp s.el ie
  obtain ⟨X,x,a⟩ := s.start_e ne ie v
  obtain ⟨Y,y,b⟩ := s.start_e ne ie w
  apply s.short_path hn il same v w a b
  have d : Disjoint ({c} : Edge n) (E.erase i) :=
    disjoint_singleton_left.mpr (fun h => s.ce (mem_of_mem_erase h))
  rcases x with rfl|rfl <;> rcases y with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr d
  · exact Or.inr d.symm
  · exact Or.inl rfl

theorem Mixed.linked (hn : 4*r+2 ≤ n) (F : Family n) (h : Mixed F r)
    (i j : Fin n) (ne : i ≠ j) : Linked F r i j := by
  obtain ⟨L,c,E,s,rfl⟩ := h
  intro p same A B v w
  rcases v.role with il | rfl | ie
  · exact s.link_l hn il p same v w
  · exact s.link_c hn ne p same v w
  · exact s.link_e hn ne ie p same v w

#print axioms Seeds.link_e
#print axioms Mixed.linked

end Four
