import DobleBloque

open Finset Erdos1020Proof
namespace Four.Next
variable {n t r k : ℕ} {K : Edge n} {F : Family n}
set_option maxHeartbeats 1500000
set_option Elab.async false

/-- If three distinguished points have three (possibly different)
    blocking witnesses, average against the same bare family. -/
lemma combine_three {A B h u v w : ℕ} (a : 0 < A) (lo : A ≤ h)
    (hu : 2*A*B ≤ B*h + A*u) (hv : 2*A*B ≤ B*h + A*v)
    (hw : 2*A*B ≤ B*h + A*w) :
    min (2*A) (A+3*B) ≤ h+u+v+w := by
  by_cases hh : 2*A ≤ h
  · omega
  apply Nat.le_of_mul_le_mul_left _ a
  by_cases c : 3*B ≤ A
  · rw [min_eq_right (by omega)]
    have t : 3*B*h + A*A ≤ A*h + 3*B*A := by
      have nb := Nat.mul_le_mul_right (h-A) c
      rw [Nat.mul_sub,Nat.mul_sub] at nb
      have := Nat.mul_le_mul_left (3*B) lo
      have := Nat.mul_le_mul_left A lo
      omega
    linarith only [hu,hv,hw,t]
  · rw [min_eq_left (by omega)]
    have t : 2*A*A + 3*B*h ≤ 3*B*(2*A) + A*h := by
      have nb := Nat.mul_le_mul_right (2*A-h) (Nat.le_of_not_ge c)
      rw [Nat.mul_sub,Nat.mul_sub] at nb
      have x := Nat.mul_le_mul_left (3*B) (Nat.le_of_not_ge hh)
      have y := Nat.mul_le_mul_left A (Nat.le_of_not_ge hh)
      rw [show 2*A*A = A*(2*A) by ring]
      omega
    linarith only [hu,hv,hw,t]

def threeLoss (n k : ℕ) :=
  min (2*n.choose (k+1)) (n.choose (k+1)+3*n.choose k)

namespace Chart
variable (d : Chart K t) {A B C : Edge n} {x y z : Fin n}

include d in
theorem three_points (cap : 3*(k+1) ≤ t) (ca : A ⊆ K) (cb : B ⊆ K) (cc : C ⊆ K)
    (ha : Blocks F A) (hb : Blocks F B) (hc : Blocks F C)
    (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    (nx : x ∉ A) (ny : y ∉ B) (nz : z ∉ C)
    (ne : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    threeLoss t k ≤ (meetFamily (segment n 3) (k+2) \ F).card := by
  have h := d.regular cap ca ha
  have hu := weighted_lists _ _ (d.mixed k ca ha hx nx)
    (d.hcard _ _ _) (d.hcard _ _ _) cap
  have hv := weighted_lists _ _ (d.mixed k cb hb hy ny)
    (d.hcard _ _ _) (d.hcard _ _ _) cap
  have hw := weighted_lists _ _ (d.mixed k cc hc hz nz)
    (d.hcard _ _ _) (d.hcard _ _ _) cap
  have lower := combine_three (Nat.choose_pos (by omega)) h hu hv hw
  have p : (∅ : Edge n) ⊆ K := empty_subset _
  have q := singleton_subset_iff.mpr hx
  have s := singleton_subset_iff.mpr hy
  have v := singleton_subset_iff.mpr hz
  rw [← d.gcard p,← d.gcard q,← d.gcard s,← d.gcard v] at lower
  have e := d.gsep p q (by simp) F (k+1) k
  have f := d.gsep p s (by simp) F (k+1) k
  have g := d.gsep q s (by simpa using ne) F k k
  have u1 := d.gsep p v (by simp) F (k+1) k
  have u2 := d.gsep q v (by simpa using xz) F k k
  have u3 := d.gsep s v (by simpa using yz) F k k
  have inc := union_subset (union_subset
    (union_subset (d.gsub p F (r:=k+1) (k:=k+2) (by simp))
      (d.gsub q F (r:=k) (k:=k+2) (by rw [card_singleton]; omega)))
    (d.gsub s F (r:=k) (k:=k+2) (by rw [card_singleton]; omega)))
    (d.gsub v F (r:=k) (k:=k+2) (by rw [card_singleton]; omega))
  have card := card_le_card inc
  rw [card_union_of_disjoint (disjoint_union_left.mpr
        ⟨disjoint_union_left.mpr ⟨u1,u2⟩,u3⟩),
      card_union_of_disjoint (disjoint_union_left.mpr ⟨f,g⟩),card_union_of_disjoint e] at card
  exact lower.trans card

end Chart

theorem triple_holes {x y z : Fin n} (d : Disjoint K (segment n 3))
    (sz : K.card + 3 + t = n) (cap : 3*(k+1) ≤ t)
    (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    (ne : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : Blocks F (K.erase x)) (b : Blocks F (K.erase y)) (c0 : Blocks F (K.erase z)) :
    threeLoss t k ≤ (meetFamily (segment n 3) (k+2) \ F).card := by
  have hn : 3 ≤ n := by omega
  let T := (univ : Edge n) \ (K ∪ segment n 3)
  have size : T.card = t := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),
      card_union_of_disjoint d,segment_count hn,card_univ,Fintype.card_fin]
    omega
  let e := (equivFinOfCardEq size).symm
  let c (i : Fin 3) : Fin n := ⟨i.val,i.isLt.trans_le hn⟩
  let grid : Chart K t := {
    c := ⟨c,fun _ _ h0 => Fin.ext (congrArg (fun x : Fin n => x.val) h0)⟩
    f := ⟨fun i => (e i).val,fun _ _ h0 => e.injective (Subtype.ext h0)⟩
    cm := fun i => segment_mem.mpr i.isLt
    dis := d
    out := fun i => (mem_sdiff.mp (e i).property).2 }
  exact grid.three_points cap (erase_subset _ _) (erase_subset _ _) (erase_subset _ _)
    a b c0 hx hy hz (notMem_erase _ _) (notMem_erase _ _) (notMem_erase _ _) ne xz yz

#print axioms triple_holes
end Four.Next
