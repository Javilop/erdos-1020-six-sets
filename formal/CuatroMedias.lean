import Rebanadas

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



namespace LP.Blocks

open scoped Classical
variable {x : Edge n → ℝ} {m : ℕ} {U A B C D Z : Edge n} {i j : Fin n}
variable {w h a b c d : List ℕ}

lemma total_avg (f : Edge m → ℝ) {a : Edge m} (u : a.card = k) :
    (∑ σ : Relabel m, f (a.map σ.toEmbedding)) =
      (Fintype.card (Relabel m):ℝ)*avg (layer m k) f := by
  have t := LP.visits f u
  have v : k ≤ m := by rw [← u];simpa using card_le_univ a
  have cnt : (layer m k).card = m.choose k := by simp [layer]
  have pos := Nat.choose_pos v
  have l := avg_eq (layer m k) f (cnt.symm ▸ pos)
  rw [cnt] at l
  apply mul_left_cancel₀ (show (m.choose k:ℝ) ≠ 0 from ne_of_gt (by exact_mod_cast pos))
  rw [t,mul_left_comm (_:ℝ) (Fintype.card (Relabel m):ℝ),l]
  rfl

variable {p q s t : ℕ}

lemma joint_avg (f g h v : Edge m → ℝ) (room : p+q+s+t ≤ m)
    (bound : ∀ A B C D : Edge m, A.card=p → B.card=q → C.card=s → D.card=t →
      Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D → v D ≤ f A + g B + h C) :
    avg (layer m t) v ≤ avg (layer m p) f + avg (layer m q) g + avg (layer m s) h := by
  let A := segment m p
  have a : A.card = p := segment_count (by omega)
  obtain ⟨B,_,ba,b⟩ := grow (r:=q) (A:=∅) (U:=A) (by simp) (by simp) (by omega)
  obtain ⟨C,_,cu,c⟩ := grow (r:=s) (A:=∅) (U:=A ∪ B) (by simp) (by simp)
    (by have := card_union_le A B; omega)
  obtain ⟨D,_,du,d⟩ := grow (r:=t) (A:=∅) (U:=(A ∪ B) ∪ C) (by simp) (by simp)
    (by have := card_union_le A B; have := card_union_le (A ∪ B) C; omega)
  have f1 := cu.symm.mono_left subset_union_left
  have f2 := cu.symm.mono_left subset_union_right
  have f3 := du.symm.mono_left (subset_union_left.trans subset_union_left)
  have f4 := du.symm.mono_left (subset_union_right.trans subset_union_left)
  have f5 := du.symm.mono_left subset_union_right
  have le (σ : Relabel m) :
      v (D.map σ.toEmbedding) ≤ f (A.map σ.toEmbedding) + g (B.map σ.toEmbedding) +
        h (C.map σ.toEmbedding) :=
    bound _ _ _ _ ((card_map _).trans a) ((card_map _).trans b)
      ((card_map _).trans c) ((card_map _).trans d)
      ((disjoint_map _).mpr ba.symm) ((disjoint_map _).mpr f1) ((disjoint_map _).mpr f3)
      ((disjoint_map _).mpr f2) ((disjoint_map _).mpr f4) ((disjoint_map _).mpr f5)
  have z := sum_le_sum (s:=univ) (fun σ _ => le σ)
  rw [sum_add_distrib,sum_add_distrib,total_avg v d,total_avg f a,total_avg g b,total_avg h c,
      ← mul_add,← mul_add] at z
  exact le_of_mul_le_mul_left z (by exact_mod_cast Fintype.card_pos)

lemma belt_avg (f g h v : Edge n → ℝ) (room : p+q+s+t ≤ U.card)
    (bound : ∀ A ∈ U.powersetCard p, ∀ B ∈ U.powersetCard q, ∀ C ∈ U.powersetCard s,
      ∀ D ∈ U.powersetCard t, Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D → v D ≤ f A + g B + h C) :
    avg (U.powersetCard t) v ≤ avg (U.powersetCard p) f + avg (U.powersetCard q) g +
      avg (U.powersetCard s) h := by
  let e := (equivFinOfCardEq (show U.card = U.card from rfl)).symm
  let ρ : Fin U.card ↪ Fin n := ⟨fun x => (e x).val,fun _ _ q => e.injective (Subtype.ext q)⟩
  have rng : (univ : Edge U.card).map ρ = U := by
    ext x
    constructor
    · intro l
      obtain ⟨i,_,rfl⟩ := mem_map.mp l
      exact (e i).property
    · intro l
      obtain ⟨i,hi⟩ := e.surjective ⟨x,l⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  have reindex (k : ℕ) (u : Edge n → ℝ) :
      avg (U.powersetCard k) u = avg (layer U.card k) (fun A => u (A.map ρ)) := by
    have eq : U.powersetCard k = ((univ : Edge U.card).map ρ).powersetCard k :=
      congrArg (Finset.powersetCard k) rng.symm
    rw [eq]
    rw [powersetCard_map,avg,card_map,sum_map]
    rfl
  have mem {k} (A : Edge U.card) (a : A.card = k) : A.map ρ ∈ U.powersetCard k := by
    refine mem_powersetCard.mpr ⟨?_,(card_map _).trans a⟩
    intro x h'
    obtain ⟨i,_,rfl⟩ := mem_map.mp h'
    exact (e i).property
  rw [reindex,reindex,reindex,reindex]
  apply joint_avg _ _ _ _ room
  intro A B C D a b c d ab ac ad bc bd cd
  exact bound _ (mem _ a) _ (mem _ b) _ (mem _ c) _ (mem _ d)
    ((disjoint_map _).mpr ab) ((disjoint_map _).mpr ac) ((disjoint_map _).mpr ad)
    ((disjoint_map _).mpr bc) ((disjoint_map _).mpr bd) ((disjoint_map _).mpr cd)

#print axioms Four.LP.Blocks.joint_avg
#print axioms Four.LP.Blocks.belt_avg

end LP.Blocks

end Four
