import Pendiente
import Simetria

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

lemma carrySlope {z : Fin n} {Z' : Edge n} (τ : Relabel n)
    (u : τ i = i) (v : τ j = j) (p : Z.map τ.toEmbedding = Z') (σ : Relabel n) :
    paidBy Z (admissibleSlope x z i j A) (τ.trans σ) =
    paidBy Z' (admissibleSlope x z i j (A.map τ.toEmbedding)) σ := by
  simp only [paidBy,admissibleSlope,gradient,Equiv.trans_toEmbedding,← map_map,p,
    map_insert,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.trans_apply,u,v]

lemma pay_change (hr : 0 < r) (hn : 4*r = n) (G : PartitionTests x r)
    {z : Fin n} {Z' : Edge n} (a : A.card+1 = r) (ne : i ≠ j)
    (ia : i ∉ A) (ja : j ∉ A) (e : Z.card = Z'.card)
    (u : i ∈ Z) (v : j ∉ Z) (u' : i ∈ Z') (v' : j ∉ Z') :
    permCost r (paidBy Z (admissibleSlope x z i j A)) ≤
      4*partBudget x r + permCost r (paidBy Z' (admissibleSlope x z i j A)) := by
  obtain ⟨τ,fi,fj,h⟩ := point_pair e u v u' v'
  rw [change_names r _ τ]
  simp only [carrySlope τ fi fj h]
  let B := A.map τ.toEmbedding
  have b : B.card+1=r := by simp [B,a]
  have ib : i ∉ B := by rw [show B = _ from rfl,mem_map_equiv,τ.symm_apply_eq.mpr fi.symm];exact ia
  have jb : j ∉ B := by rw [show B = _ from rfl,mem_map_equiv,τ.symm_apply_eq.mpr fj.symm];exact ja
  have t := derivative_gap hr hn G b a ne ib jb ia ja
  apply le_trans _ (add_le_add t le_rfl)
  apply total_triangle r
  intro σ
  change paidBy Z' (admissibleSlope x z i j B) σ ≤ _
  by_cases q : quiet (Z'.map σ.toEmbedding)
  · by_cases off : z ≠ σ i ∧ z ≠ σ j
    · simp only [paidBy,admissibleSlope,if_pos q,if_pos off]
      simpa only [sub_zero] using abs_sub_le (gradient x i j B σ) (gradient x i j A σ) 0
    · simp only [paidBy,admissibleSlope,if_pos q,if_neg off,add_zero]
      exact abs_nonneg _
  · simp only [paidBy,if_neg q,add_zero]
    exact abs_nonneg _

#print axioms Four.LP.pay_change

end LP

end Four
