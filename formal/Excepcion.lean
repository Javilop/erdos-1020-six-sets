import Tamiz

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {F : Family n} {J : Edge n} {z : ℕ}

theorem Game.trim (G : Game F r) (mem : J ∈ F) :
    Blocks F (cut J (4*r)) := by
  intro a d ds ha
  apply no_small_cuts G (Fin.cons J a)
  · intro i
    induction i using Fin.cases with
    | zero => simpa using mem
    | succ x => simpa using ha x
  · intro t h _ i j ne
    let I : Fin 4 → Edge n := Fin.cons J a
    let II : Fin 4 → Edge n := Fin.cons (cut J (4*r)) a
    have sub (x : Fin 4) : cut (I x) t ⊆ II x := by
      unfold I II
      induction x using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        exact fun _ hx => mem_filter.mpr
          ⟨(mem_filter.mp hx).1,((mem_filter.mp hx).2).trans h⟩
      | succ _ =>
        simp only [Fin.cons_succ]
        exact filter_subset _ _
    exact Disjoint.mono (sub i) (sub j) (pack4 a d ds i j ne)

lemma Game.by_omission (G : Game F r) (miss : face n z ∉ F)
    (V : (frozenCell z).Valid n r 0) {u : ℕ}
    (bounds : ∀ i : Fin (n+1), min r (min (i.val-3) (1+(i.val-u))) ≤
      (frozenCell z).val ∅ i.val) {a} (h : a ∈ outs F) : 2 ≤ occ a u := by
  obtain ⟨mem,ho⟩ := mem_filter.mp h
  have v := G.uniform _ mem
  by_contra! less
  apply miss
  refine move_earlier G.sh a _ mem (v.trans (V.size ∅).symm) ?_
  intro t ht
  change occ a t ≤ occ ((frozenCell z).points n ∅) t
  rw [V.occ_eq ∅ t ht]
  apply le_trans _ (bounds ⟨t,Nat.lt_succ_iff.mpr ht⟩)
  exact le_min ((occ_cap a t).trans v.le)
    (le_min (prefix_limit ho ht) (past_one ht (by omega)))

def middle (n : ℕ) := segment n 5 \ segment n 3

lemma middle_size (hn : 5 ≤ n) : (middle n).card = 2 := by
  unfold middle
  rw [card_sdiff_of_subset,segment_count hn,segment_count (by omega : 3 ≤ n)]
  · exact fun _ h => segment_mem.mpr ((segment_mem.mp h).trans_le (by decide : 3 ≤ 5))

lemma middle_bound (G : Game F 3) (hn : 5 ≤ n)
    (hits : ∀ a ∈ outs F, 2 ≤ occ a 5) : (outs F).card ≤ n-5 := by
  let D := (univ : Edge n) \ segment n 5
  let f (a : Edge n) := a \ middle n
  have fixed (a) (ha : a ∈ outs F) : cut a 5 = middle n := by
    have v := (mem_filter.mp ha).2
    have sub : cut a 5 ⊆ middle n := fun _ h =>
      mem_sdiff.mpr ⟨segment_mem.mpr (mem_filter.mp h).2,
        fun hi => disjoint_left.mp (outside_avoids _ v) (mem_filter.mp h).1 hi⟩
    exact eq_of_subset_of_card_le sub ((middle_size hn).le.trans (hits a ha))
  have ok (a) (ha : a ∈ outs F) : middle n ⊆ a := by
    rw [←fixed a ha]
    exact filter_subset _ _
  have inc : (outs F).image f ⊆ D.powersetCard 1 := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    apply mem_powersetCard.mpr
    constructor
    · intro x hx
      obtain ⟨h,hx⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨mem_univ _,fun hv => hx ?_⟩
      rw [←fixed a ha]
      exact mem_filter.mpr ⟨h,segment_mem.mp hv⟩
    · unfold f
      rw [card_sdiff_of_subset (ok a ha),middle_size hn,G.uniform _ (mem_filter.mp ha).1]
  have inj : Set.InjOn f (↑(outs F)) := by
    intro a ha b hb eq
    exact (sdiff_union_of_subset (ok a ha)).symm.trans
      ((congrArg (fun s : Edge n => s ∪ middle n) eq).trans (sdiff_union_of_subset (ok b hb)))
  have count := card_le_card inc
  have ds : D.card = n-5 := by
    unfold D
    rw [card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,segment_count hn]
  rw [card_image_of_injOn inj,card_powersetCard,ds,Nat.choose_one_right] at count
  exact count

set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem second_branch {H : Family 16} (G : Game H 3)
    (hJ : face 16 3753119801642978293741518848 ∈ H)
    (hY : face 16 3772769643536397027156164608 ∉ H) :
    H.card ≤ 230 := by
  have out := middle_bound G (by decide)
    (fun _ ha => G.by_omission hY (by rfl) (by decide +kernel) ha)
  have cutJ := G.trim hJ
  rw [show cut (face 16 3753119801642978293741518848) (4*3) = middle 16 by
        decide +kernel] at cutJ
  have h := many_missing (k:=2) (by decide) (by decide +kernel) (by decide +kernel) cutJ
  have p := distance_id H (meetFamily (segment 16 3) 3)
  rw [meet_count (segment_count (by decide : 3 ≤ 16))] at p
  rw [outs_eq G.uniform] at out
  rw [show (16-(middle 16).card-3).choose 2 = 55 by decide +kernel] at h
  rw [show star 16 3 = 274 by decide +kernel] at p
  rw [show (2+1 : ℕ) = 3 by rfl] at h
  unfold distance at p
  omega

#print axioms second_branch
end Four
