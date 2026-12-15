import PrefijosMedia
import PromedioMarcas

open Finset Erdos1020Proof
namespace Four.Next
variable {n t j : ℕ} {S K : Edge n} {F : Family n}
set_option maxHeartbeats 1500000
set_option Elab.async false
namespace Chart
variable (d : Chart K t)

theorem charge_seven (s : S.card = 7) (inc : S ⊆ K)
    (bl : ∀ R ∈ S.powersetCard 4, Blocks F (K \ R))
    (b : ℕ → Fin 3 → Edge t) (size : ∀ j i, (b j i).card = 5-j)
    (sep : ∀ j l i u, i ≠ u → Disjoint (b j i) (b l u)) :
    Window.Guard S (d.toll F b) := by
  intro R rs small p le dis
  obtain ⟨V,rv,vs,sz⟩ := exists_subsuperset_card_eq rs small (by omega)
  let a (i) := d.petal i (b (p i).card i)
  have cut (i) : p i ⊆ K := (le i).trans (rs.trans inc)
  have away (i) : Disjoint (K \ V) (p i ∪ a i) := by
    refine disjoint_union_right.mpr ⟨?_,Disjoint.mono_left sdiff_subset (d.dk _ _)⟩
    exact disjoint_left.mpr fun _ u h => (mem_sdiff.mp u).2 (rv (le _ h))
  have ds (i u) (ne : i ≠ u) : Disjoint (p i ∪ a i) (p u ∪ a u) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨dis i u ne,Disjoint.mono_left (cut i) (d.dk _ _)⟩,
       disjoint_union_right.mpr ⟨(Disjoint.mono_left (cut u) (d.dk _ _)).symm,
         d.petals ne (sep _ _ i u ne)⟩⟩
  obtain ⟨i,h⟩ := not_forall.mp (bl V (mem_powersetCard.mpr ⟨vs,sz⟩)
    (fun i => p i ∪ a i) away ds)
  exact ⟨i,le_of_eq (if_pos (d.hmem.mpr ⟨size _ _,h⟩)).symm⟩

theorem tier_sum (inc : S ⊆ K) :
    (∑ j ∈ range 5, (d.tier F S j).card) ≤
      (meetFamily (segment n 3) 6 \ F).card := by
  have dj : Set.PairwiseDisjoint (↑(range 5) : Set ℕ) (d.tier F S) :=
    fun _ _ _ _ h => d.tsep inc h
  rw [← card_biUnion dj]
  refine card_le_card ?_
  intro x hx
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
  exact d.tsub inc (Nat.le_of_lt (mem_range.mp hj)) h

include d in
theorem lower_seven (cap : t = 15 ∨ t = 16) (s : S.card = 7) (inc : S ⊆ K)
    (bl : ∀ R ∈ S.powersetCard 4, Blocks F (K \ R)) :
    Window.need t ≤ (meetFamily (segment n 3) 6 \ F).card := by
  have hc : 3*5 ≤ t := by omega
  have ex (l : ℕ) (i : Fin 3) : ∃ v ⊆ bunch3 hc i, v.card = 5-l :=
    exists_subset_card_eq ((Nat.sub_le _ _).trans (bsize3 hc i).ge)
  choose b sub size using ex
  let c (σ : Equiv.Perm (Fin t)) (j : ℕ) := markedCount S j (d.toll F (relabel b σ))
  have per (σ : Equiv.Perm (Fin t)) :
      Window.need t ≤ ∑ j ∈ range 5, t.choose (5-j) * c σ j := by
    have pr := d.charge_seven s inc bl (relabel b σ) (fun l i => (card_map _).trans (size l i))
      (fun j l i u ne => (disjoint_map σ.toEmbedding).mpr
        (Disjoint.mono (sub j i) (sub l u) (bdis3 hc ne)))
    exact Window.priced cap s pr
  let p := Fintype.card (Equiv.Perm (Fin t))
  have v := sum_le_sum (s:=univ) (fun σ _ => per σ)
  rw [sum_const,card_univ,smul_eq_mul,sum_comm] at v
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p from Fintype.card_pos)
  refine le_trans ?_ (Nat.mul_le_mul_left p (d.tier_sum inc))
  refine v.trans_eq ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum]
  exact d.average_tier inc j b size
end Chart

theorem seven_marked_holes (d : Disjoint K (segment n 3)) (sz : K.card + 3 + t = n)
    (cap : t = 15 ∨ t = 16) (s : S.card = 7) (inc : S ⊆ K)
    (bl : ∀ R ∈ S.powersetCard 4, Blocks F (K \ R)) :
    Window.need t ≤ (meetFamily (segment n 3) 6 \ F).card := by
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
  exact grid.lower_seven cap s inc bl

#print axioms seven_marked_holes
#print axioms Chart.tier_sum
#print axioms Chart.lower_seven
end Four.Next
