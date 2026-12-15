import Holgura

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

lemma swap_stable (a : i ∈ A ↔ j ∈ A) :
    A.map (Equiv.swap i j).toEmbedding = A := by
  ext t
  rw [mem_map_equiv,Equiv.symm_swap,Equiv.swap_apply_def]
  split
  · rename_i h;subst t;exact a.symm
  split
  · rename_i h;subst t;exact a
  exact Iff.rfl

lemma point_pair {Z' : Edge n} (e : Z.card = Z'.card)
    (u : i ∈ Z) (v : j ∉ Z) (u' : i ∈ Z') (v' : j ∉ Z') :
    ∃ τ : Relabel n, τ i = i ∧ τ j = j ∧ Z.map τ.toEmbedding = Z' := by
  obtain ⟨ρ,hρ⟩ := Equiv.Perm.exists_map_finset_eq Z Z' e
  have pi : ρ i ∈ Z' := hρ ▸ mem_map.mpr ⟨i,u,rfl⟩
  let η := ρ.trans (Equiv.swap (ρ i) i)
  have he : Z.map η.toEmbedding = Z' := by
    rw [show η = _ from rfl,Equiv.trans_toEmbedding,← map_map,hρ]
    exact swap_stable (iff_of_true pi u')
  have fi : η i = i := Equiv.swap_apply_left _ _
  have pj : η j ∉ Z' := by
    rw [← he,mem_map_equiv,Equiv.symm_apply_apply]
    exact v
  refine ⟨η.trans (Equiv.swap (η j) j),?_,Equiv.swap_apply_left _ _,?_⟩
  · rw [Equiv.trans_apply,fi]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => pj (h ▸ u')) (fun h => v' (h ▸ u'))
  · rw [Equiv.trans_toEmbedding,← map_map,he]
    exact swap_stable (iff_of_false pj v')

lemma change_names (r : ℕ) (g : Relabel n → ℝ) (τ : Relabel n) :
    permCost r g = permCost r (fun σ => g (τ.trans σ)) := by
  unfold permCost
  congr 1
  refine sum_bij' (fun σ _ => τ.symm.trans σ) (fun σ _ => τ.trans σ)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro σ _
    ext t; simp
  · intro σ _
    ext t; simp
  · intro σ _
    have h : τ.trans (τ.symm.trans σ) = σ := by ext t; simp
    rw [h]

#print axioms Four.LP.point_pair
#print axioms Four.LP.change_names

end LP

end Four
