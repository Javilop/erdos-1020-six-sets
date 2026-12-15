import ParesHM
import Cierre16

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {F : Family n} {E : Edge n} {c : Fin n}

lemma reduced_seeds (hn : 3 ≤ n) (hc : c ∈ segment n 3) (hr : 3 ≤ r)
    (dis : Disjoint E (segment n 3))
    (size : E.card = r ∨ (r = 3 ∧ E.card = 2)) :
    Seeds ((segment n 3).erase c) c E r := by
  refine ⟨?_,notMem_erase _ _,?_,hr,size⟩
  · rw [card_erase_of_mem hc,segment_count hn]
  · rwa [insert_erase hc]

lemma Game.single_outside (G : Game F (k+1)) (hr : 3 ≤ k+1)
    (hn : 4*(k+1)+1 ≤ n) (ho : (outs F).Nonempty) (sm : (outs F).card < 2)
    (opt : star n (k+1) + 1 ≤ F.card + (n-(k+1+3)).choose k) :
    Mixed F (k+1) := by
  have pos := card_pos.mpr ho
  obtain ⟨a,eq⟩ := card_eq_one.mp (show (outs F).card = 1 by omega)
  obtain ⟨ha,h⟩ := mem_filter.mp (show a ∈ outs F by rw [eq];simp)
  have size := G.uniform a ha
  have dis := outside_avoids _ h
  have loss := holes_and_outs F G.uniform (by omega)
  obtain ⟨c,hc,miss⟩ := exact_holes (k:=k) (by omega) dis (by omega) (G.blocks ha)
    (by rw [size,Nat.sub_sub];omega)
  have s := reduced_seeds (by omega) hc hr dis (Or.inl size)
  refine ⟨_,_,_,s,?_⟩
  have d := decomposition F G.uniform miss
  rw [s.to_hm size,hm,insert_erase hc]
  rw [eq,singleton_union] at d
  exact d

lemma Game.exterior_pair (G : Game F 3) (hn : 16 ≤ n) (opt : F.card = hmBound n 3)
    (bl : Blocks F (middle n)) (hits : ∀ a ∈ outs F, 2 ≤ occ a 5) : Mixed F 3 := by
  have hn3 : 3 ≤ n := by omega
  have hn5 : 5 ≤ n := by omega
  have sz := middle_size hn5
  have dis : Disjoint (middle n) (segment n 3) := sdiff_disjoint
  have out := middle_bound G hn5 hits
  have loss := holes_and_outs F G.uniform hn3
  have p := Nat.choose_succ_succ (n-6) 1
  rw [show (n-6).succ = n-5 by omega,Nat.choose_one_right,show (1:ℕ).succ=2 by rfl] at p
  change F.card = star n 3 + 1 - (n-6).choose 2 at opt
  obtain ⟨c,hc,miss⟩ := exact_holes (k:=2) hn3 dis (by omega) bl
    (by rw [sz,Nat.sub_sub];change (meetFamily (segment n 3) 3 \ F).card ≤ (n-5).choose 2;omega)
  have s := reduced_seeds hn3 hc (by decide : 3 ≤ 3) dis (Or.inr ⟨rfl,sz⟩)
  refine ⟨_,_,_,s,?_⟩
  have sub : outs F ⊆ extra ((segment n 3).erase c) c (middle n) := by
    intro a ha
    obtain ⟨am,v⟩ := mem_filter.mp ha
    have d := outside_avoids _ v
    have sub : cut a 5 ⊆ middle n := fun _ h =>
      mem_sdiff.mpr ⟨segment_mem.mpr (mem_filter.mp h).2,
        fun hi => disjoint_left.mp d (mem_filter.mp h).1 hi⟩
    have fixed := eq_of_subset_of_card_le sub (sz.le.trans (hits a ha))
    rw [extra_mem s sz,insert_erase hc,← fixed]
    exact ⟨G.uniform _ am,d,filter_subset _ _⟩
  apply eq_of_subset_of_card_le
  · have aux := decomposition F G.uniform miss
    rw [hybrid_pair s sz,insert_erase hc]
    exact (le_of_eq aux).trans (union_subset_union sub Subset.rfl)
  · have bound := s.count (by omega)
    change (hybrid _ _ _ _).card + (n-6).choose 2 = star n 3 + 1 at bound
    omega

set_option maxHeartbeats 0
set_option maxRecDepth 90000

lemma first_model3 (F : Family 16) (G : Game F 3) (ho : (outs F).Nonempty)
    (q : star 16 3 + 1 ≤ F.card + (16-6).choose 2) : Mixed F 3 := by
  have lo : 230 ≤ F.card := by
    rw [show star 16 3 = 274 by decide +kernel,
      show (16-6 : ℕ).choose 2 = 45 by decide +kernel] at q
    omega
  by_cases many : 2 ≤ (outs F).card
  · have Y : face 16 3772769643536397027156164608 ∉ F := fun m =>
      (ImpconY.solve G m).not_gt lo
    have J : face 16 3753119801642978293741518848 ∈ F := by
      by_contra no
      exact (ImpsinW.solve G (G.out1 (by decide) many (by rfl) (by decide +kernel)) no).not_gt lo
    have bl := G.trim J
    rw [show cut (face 16 3753119801642978293741518848) (4*3) = middle 16 by
        decide +kernel] at bl
    refine G.exterior_pair (by decide) ?_ bl (fun _ ha =>
      G.by_omission Y (by rfl) (by decide +kernel) ha)
    exact (le_antisymm (second_branch G J Y) lo).trans (by decide +kernel)
  exact G.single_outside (by decide) (by decide) ho (by omega) q

#print axioms first_model3

end Four
