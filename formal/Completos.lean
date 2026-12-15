import Relleno

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {L E A B C D S U X Y : Edge n} {c i j x y : Fin n} {p : Edge n → Prop}

lemma Seeds.free_centre {R : Edge n} (s : Seeds L c E r)
    (hn : 4*r ≤ n) (il : i ∈ L)
    (v : Variable (hybrid L c E r) r i j A) (w : Variable (hybrid L c E r) r i j R)
    (clean : Trace L c E ∅ R) : PairOff (hybrid L c E r) (banned i j A R) := by
  obtain ⟨b,hb⟩ := card_pos.mp
    (show 0 < (L.erase i).card by rw [card_erase_of_mem il,s.two];decide)
  obtain ⟨bi,bl⟩ := mem_erase.mp hb
  have bj : b ≠ j := fun t => v.jl (t ▸ bl)
  have bu := away_banned bi bj (disjoint_left.mp v.dl.symm bl) (disjoint_left.mp w.dl.symm bl)
  obtain ⟨Y,y,yl,sub,d,ok⟩ := side_pair s v
  have ry : Disjoint R Y := by
    refine Disjoint.mono_right sub (disjoint_insert_right.mpr ⟨?_,?_⟩)
    · exact clean.no_c (notMem_empty _)
    · exact clean.no_e (by simp)
  have iY : i ∉ Y := disjoint_left.mp yl.symm il
  have h := disjoint_insert_right.mp d
  have uy := banned_out iY h.1 h.2.symm ry
  have p := ban_card v w
  exact complete_pair (r:=r) (X:={b}) (by omega)
    (by rw [card_singleton];have := s.rank;omega)
    y (disjoint_singleton_right.mpr bu) uy
    (disjoint_singleton_left.mpr (disjoint_left.mp yl.symm bl))
    (fun _ z h => hybrid_mem.mpr ⟨z,.inl (kernel_meet h (by simpa using bl))⟩)
    (fun _ z h => hybrid_mem.mpr ⟨z,ok _ h⟩)

theorem Seeds.link_l (s : Seeds L c E r) (hn : 4*r+2 ≤ n) (il : i ∈ L) :
    Linked (hybrid L c E r) r i j := by
  intro p same A B v w
  have yes : test L c E (insert i (∅ : Edge n)) :=
    .inl (fun h => disjoint_left.mp h (mem_insert_self _ _) il)
  obtain ⟨R,t,cl,ar,br⟩ := s.extend_variable hn v w (by simp) (by simp) yes (one_fails s v.jl)
  exact (same v t ar (s.free_centre (by omega) il v t cl)).trans
    (same w t br (s.free_centre (by omega) il w t cl)).symm

lemma Seeds.neutral_step (s : Seeds L c E r) (hn : 4*r+2 ≤ n) (il : i ∉ L)
    (same : Coherent (hybrid L c E r) r i j p)
    (v : Variable (hybrid L c E r) r i j A) (w : Variable (hybrid L c E r) r i j B)
    (d : Disjoint A B) : p A ↔ p B :=
  same v w d (s.two_neutral (by omega) il v w)

lemma Seeds.neutral_bridge (s : Seeds L c E r) (hn : 4*r+2 ≤ n) (il : i ∉ L)
    (same : Coherent (hybrid L c E r) r i j p)
    (v : Variable (hybrid L c E r) r i j A) (w : Variable (hybrid L c E r) r i j B)
    (size : X.card ≤ r-1) (dis : Disjoint X (banned i j A B))
    (yes : test L c E (insert i X)) (no : ¬test L c E (insert j X)) : p A ↔ p B := by
  obtain ⟨R,t,_,ar,br⟩ := s.extend_variable hn v w size dis yes no
  exact (s.neutral_step hn il same v t ar).trans (s.neutral_step hn il same w t br).symm

#print axioms Seeds.link_l

end Four
