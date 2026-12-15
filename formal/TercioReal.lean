import Exactitud
import Tres

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

/-- Every r-subset of the complement of an r-set has this many
    choices of a disjoint r-set through a prescribed point. -/
def partners (r : ℕ) := (3*r-1).choose (r-1)

lemma partners_eq (hr : 0 < r) : (3*r).choose r = 3 * partners r := by
  have h := Nat.add_one_mul_choose_eq (3*r-1) (r-1)
  rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel hr] at h
  apply Nat.eq_of_mul_eq_mul_left hr
  unfold partners
  calc
    _ = _ := Nat.mul_comm r _
    _ = _ := h.symm
    _ = _ := by ac_rfl

lemma average_three {z : ℝ} (hr : 0 < r) (y : Edge (3*r) → ℝ)
    (bound : ∀ a : Fin 3 → Edge (3*r), (∀ i, (a i).card = r) →
      (∀ i j, i ≠ j → Disjoint (a i) (a j)) → z ≤ ∑ i, y (a i)) :
    (partners r : ℝ) * z ≤ size y r := by
  let V := bunch3 (le_rfl : 3*r ≤ 3*r)
  let p := Fintype.card (Equiv.Perm (Fin (3*r)))
  have lim : (p : ℝ) * z ≤
      ∑ σ : Equiv.Perm (Fin (3*r)), ∑ i, y ((V i).map σ.toEmbedding) := by
    have le (σ : Equiv.Perm (Fin (3*r))) :
        z ≤ ∑ i, y ((V i).map σ.toEmbedding) :=
      bound _ (fun i => (card_map _).trans (bsize3 _ i))
        fun _ _ ne => (disjoint_map σ.toEmbedding).mpr (bdis3 _ ne)
    simpa [p] using sum_le_sum (s:=univ) (fun σ _ => le σ)
  rw [sum_comm] at lim
  have a := mul_le_mul_of_nonneg_left lim (Nat.cast_nonneg (α:=ℝ) ((3*r).choose r))
  rw [mul_sum] at a
  have e (i : Fin 3) := visits y (bsize3 (le_rfl : 3*r ≤ 3*r) i)
  change ∀ i, _ * (∑ σ : Equiv.Perm (Fin (3*r)), y ((V i).map σ.toEmbedding)) =
    (p:ℝ) * size y r at e
  simp only [e,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at a
  simp only [partners_eq hr,
    Nat.cast_mul,Nat.cast_ofNat] at a
  have q : 0 < (p:ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ q
  linarith only [a]

theorem average_universe {z : ℝ} (hr : 0 < r) (s : U.card = 3*r) (y : Edge n → ℝ)
    (bound : ∀ a : Fin 3 → Edge n, (∀ i, a i ⊆ U) → (∀ i, (a i).card = r) →
      (∀ i j, i ≠ j → Disjoint (a i) (a j)) → z ≤ ∑ i, y (a i)) :
    (partners r : ℝ) * z ≤ ∑ A ∈ U.powersetCard r, y A := by
  let d := (equivFinOfCardEq s).symm
  let f : Fin (3*r) ↪ Fin n := ⟨fun x => (d x).val,fun _ _ h => d.injective (Subtype.ext h)⟩
  have rng : (univ : Edge (3*r)).map f = U := by
    ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact (d i).property
    · intro h
      obtain ⟨i,hi⟩ := d.surjective ⟨x,h⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  rw [← rng,powersetCard_map,sum_map]
  apply average_three hr (fun A => y (A.map f))
  intro a u w
  refine bound (fun i => (a i).map f) ?_ (fun _ => (card_map _).trans (u _))
    (fun _ _ ne => (disjoint_map f).mpr (w _ _ ne))
  intro i x hx
  obtain ⟨z,_,rfl⟩ := mem_map.mp hx
  exact (d z).property

#print axioms Four.LP.average_universe

end LP

end Four
