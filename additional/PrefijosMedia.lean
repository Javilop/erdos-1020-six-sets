import PrefijosBase
import MarcasCuatro

open Finset Erdos1020Proof
namespace Four.Next.Window
variable {n j t : ℕ} {S : Edge n} {w : Edge n → Fin 3 → ℕ}
set_option maxHeartbeats 1500000
set_option Elab.async false

/-- Orbit counting for arbitrary nonnegative integer weights. -/
theorem weighted (f : Edge 7 → ℕ) {a : Edge 7} (ha : a.card = j) :
    Nat.choose 7 j * (∑ σ : Equiv.Perm (Fin 7), f (a.map σ.toEmbedding)) =
      Fintype.card (Equiv.Perm (Fin 7)) *
        ∑ Q ∈ (univ : Edge 7).powersetCard j, f Q := by
  let V := (univ : Edge 7).powersetCard j
  have eq (σ : Equiv.Perm (Fin 7)) :
      f (a.map σ.toEmbedding) = ∑ Q ∈ V, f Q * bit {Q} (a.map σ.toEmbedding) := by
    have mem : a.map σ.toEmbedding ∈ V :=
      mem_powersetCard.mpr ⟨subset_univ _,(card_map _).trans ha⟩
    simp [bit,mul_ite,mem]
  rw [sum_congr rfl (fun σ _ => eq σ),sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro Q hQ
  rw [← mul_sum,mul_left_comm]
  have u := total_visits ({Q} : Family 7)
    (fun b h => (mem_singleton.mp h).symm ▸ (mem_powersetCard.mp hQ).2) ha
  simp only [card_singleton,Nat.mul_one] at u
  unfold visits at u
  rw [u]
  exact Nat.mul_comm _ _

theorem priced (ht : t = 15 ∨ t = 16) (sz : S.card = 7) (safe : Guard S w) :
    need t ≤ ∑ j ∈ range 5, t.choose (5-j) * markedCount S j w := by
  let f := (equivFinOfCardEq sz).symm
  let e : Fin 7 ↪ Fin n := ⟨fun i => (f i).val,fun _ _ h => f.injective (Subtype.ext h)⟩
  have into (x) : e x ∈ S := (f x).property
  have identify : (univ : Edge 7).map e = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact into i
    · intro hx
      exact mem_map.mpr ⟨f.symm ⟨x,hx⟩,mem_univ _,congrArg Subtype.val (f.apply_symm_apply _)⟩
  let p := Fintype.card (Equiv.Perm (Fin 7))
  let cost (σ : Equiv.Perm (Fin 7)) (j : ℕ) (i : Fin 3) :=
    w (((initial i j).map σ.toEmbedding).map e) i
  have obs (σ : Equiv.Perm (Fin 7)) :
      need t ≤ ∑ j ∈ range 5, weight t j * ∑ i, cost σ j i := by
    simp only [cost,map_map]
    exact fixed ht safe (σ.toEmbedding.trans e) (fun x => into _)
  have bound := sum_le_sum (s:=univ) (fun σ _ => obs σ)
  rw [sum_const,card_univ,smul_eq_mul,sum_comm] at bound
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p from Fintype.card_pos)
  refine bound.trans_eq ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [← mul_sum,weight,mul_comm (Nat.choose 7 j),mul_assoc,mul_left_comm p]
  apply congrArg (t.choose (5-j) * ·)
  rw [sum_comm,mul_sum]
  unfold markedCount
  rw [← identify,powersetCard_map,sum_map,sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  exact weighted (fun Q => w (Q.map e) i) (initial_size i j (by
    have := mem_range.mp hj
    omega))

#print axioms weighted
#print axioms priced
end Four.Next.Window
