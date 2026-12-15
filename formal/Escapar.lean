import CosteFijo

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

noncomputable def clippedLoss (x : Edge n → ℝ) (i : Fin n) (A : Edge n) : ℝ :=
  if i ∈ A then 0 else insideLoss x A

lemma clipped_sum (x : Edge n → ℝ) (i : Fin n) (r : ℕ) :
    size (clippedLoss x i) r = holes x i r := by
  unfold size holes
  rw [split_layer i]
  have e : (∑ A ∈ throughLayer i r, clippedLoss x i A) = 0 := by
    exact sum_eq_zero fun A a => if_pos (mem_rim.mp a).2
  rw [e,add_zero]
  exact sum_congr rfl fun A a => if_neg (mem_core.mp a).2


lemma clipped_nonneg (G : PartitionTests x r) (z : Fin n) (a : A.card = r) (σ : Relabel n) :
    0 ≤ clippedLoss x z (A.map σ.toEmbedding) := by
  unfold clippedLoss
  split
  · exact le_rfl
  · exact lossAt_pos G a σ

lemma move_off (hr : 0 < r) (hn : 4*r = n) (G : PartitionTests x r)
    {z : Fin n} (hp : z.val+1 = n) (a : A.card+1 = r) (ja : j ∉ A)
    (s : Z.card = r) (jz : j ∉ Z) (i : Fin n) (σ : Relabel n) :
    paidBy Z (fun ρ => clippedLoss x z ((insert i A).map ρ.toEmbedding)) σ ≤
    paidBy Z (admissibleSlope x z i j A) σ +
    paidBy Z (fun ρ => clippedLoss x z ((insert j A).map ρ.toEmbedding)) σ := by
  by_cases q : quiet (Z.map σ.toEmbedding)
  · have inZ := full_quiet hr hn hp ((card_map _).trans s) q
    have away : z ≠ σ j := by
      intro h
      rw [mem_map_equiv,h,Equiv.symm_apply_apply] at inZ
      exact jz inZ
    simp only [paidBy,if_pos q]
    by_cases inz : z ∈ (insert i A).map σ.toEmbedding
    · simp only [clippedLoss,if_pos inz]
      exact add_nonneg (slope_pos _ _ _ _ _ _) (clipped_nonneg G z
        ((card_insert_of_notMem ja).trans a) σ)
    · have off : z ≠ σ i := fun e => inz (mem_map.mpr ⟨i,mem_insert_self _ _,e.symm⟩)
      have out : z ∉ (insert j A).map σ.toEmbedding := by
        intro h
        obtain ⟨t,tj,f⟩ := mem_map.mp h
        rcases mem_insert.mp tj with t'|t'
        · subst t
          exact away f.symm
        · exact inz (mem_map.mpr ⟨t,mem_insert_of_mem t',f⟩)
      rw [clippedLoss,if_neg inz,clippedLoss,if_neg out,admissibleSlope,if_pos ⟨off,away⟩]
      unfold gradient insideLoss
      linarith only [neg_le_abs (x ((insert i A).map σ.toEmbedding) -
        x ((insert j A).map σ.toEmbedding))]
  · simp only [paidBy,if_neg q,add_zero,le_refl]

lemma clipped_forced (hr : 0 < r) (hn : 4*r = n) (G : PartitionTests x r)
    (hp : i.val+1 = n) (a : A.card = r) (z : Z.card = r) :
    permCost r (paidBy Z (fun σ => clippedLoss x i (A.map σ.toEmbedding))) ≤
      (68*((A ∩ Z).card:ℝ)+1)*partBudget x r := by
  let f (B : Edge n) := paidBy Z (fun σ => clippedLoss x i (B.map σ.toEmbedding))
  have pos := budget_pos hr hn G
  have bound : ∀ d : ℕ, ∀ T : Edge n, T.card = r → (T ∩ Z).card = d →
      permCost r (f T) ≤ (68*(d:ℝ)+1)*partBudget x r := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro T t u
      by_cases tb : Disjoint T Z
      · have zero : d = 0 := by rw [← u,disjoint_iff_inter_eq_empty.mp tb,card_empty]
        rw [zero,Nat.cast_zero,mul_zero,zero_add,one_mul]
        apply le_trans _ (forced_payment hr hn G t z tb)
        apply total_le
        intro σ
        unfold f paidBy
        by_cases q : quiet (Z.map σ.toEmbedding)
        · simp only [if_pos q]
          unfold clippedLoss
          split
          · exact lossAt_pos G t σ
          · exact le_rfl
        · simp only [if_neg q,le_refl]
      obtain ⟨k,kt,kz⟩ := not_disjoint_iff.mp tb
      obtain ⟨j,_,jout⟩ := not_subset.mp (show ¬(univ : Edge n) ⊆ T ∪ Z from by
        intro sub
        have h := (card_le_card sub).trans (card_union_le _ _)
        rw [card_univ,Fintype.card_fin] at h
        omega)
      have jt : j ∉ T := fun h => jout (mem_union_left _ h)
      have jz : j ∉ Z := fun h => jout (mem_union_right _ h)
      let R := T.erase k
      have rr : R.card+1=r := (card_erase_add_one kt).trans t
      have kr : k ∉ R := notMem_erase _ _
      have jr : j ∉ R := fun e => jt (mem_of_mem_erase e)
      have ne : k ≠ j := fun e => jt (e ▸ kt)
      have e : insert k R = T := insert_erase kt
      have sub : insert j R ∩ Z ⊂ T ∩ Z := by
        constructor
        · intro y h
          obtain ⟨yt,yz⟩ := mem_inter.mp h
          exact mem_inter.mpr ⟨mem_of_mem_erase ((mem_insert.mp yt).resolve_left
            (fun v => jz (v ▸ yz))),yz⟩
        · intro sub
          have p := (mem_inter.mp (sub (mem_inter.mpr ⟨kt,kz⟩))).1
          exact kr ((mem_insert.mp p).resolve_left ne)
      have small := (card_lt_card sub).trans_eq u
      have step := anchored_slope hr hn G hp rr ne kr jr z kz jz
      have rest := ih _ small _ ((card_insert_of_notMem jr).trans rr) rfl
      have first := total_triangle r (move_off hr hn G hp rr jr z jz k)
      rw [e] at first
      apply le_trans first
      apply le_trans (add_le_add step rest)
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ pos
      have le : (((insert j R ∩ Z).card:ℝ)+1) ≤ (d:ℝ) := by exact_mod_cast small
      linarith only [le]
  exact bound _ A a rfl

#print axioms Four.LP.move_off
#print axioms Four.LP.clipped_forced

end LP
end Four
