import FamiliasCortas
import Recuento
import CuatroResultados

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


variable {L M E D A B S T : Edge n} {c d i j : Fin n} {F : Family n}

/-- The extra term in rank three is indexed by a two-element set of
    universal centres and an unordered, disjoint three-element set. -/
def population (n r : ℕ) :=
  if n ≤ 4*r+1 then n.choose (4*r-1) else
  if (r=3 ∧ n≤15) ∨ (r=4 ∧ n≤19) ∨ (r=5 ∧ n≤22) then n.choose 7 else
  n.choose 2 * ((n-2) * (n-3).choose r + (if r=3 then (n-2).choose 3 else 0))

lemma layers_injective (hr : 0 < r) (le : r ≤ k) (s : S.card = k) (t : T.card = k)
    (eq : S.powersetCard r = T.powersetCard r) : S = T := by
  apply eq_of_subset_of_card_le _ (by omega)
  intro x hx
  obtain ⟨B,h,inc,b⟩ := exists_subsuperset_card_eq
    (show ({x} : Edge n) ⊆ S from singleton_subset_iff.mpr hx)
    (show ({x} : Edge n).card ≤ r by rw [card_singleton];omega) (by omega)
  have m : B ∈ T.powersetCard r := eq ▸ (mem_powersetCard.mpr ⟨inc,b⟩ :
    B ∈ S.powersetCard r)
  exact (mem_powersetCard.mp m).1 (h (mem_singleton_self _))

theorem count_restricted (hr : 3 ≤ r) (hn : 4*r ≤ n) (v : Restricted n r) :
    (restrictedLayer n r (expected n r)).card = population n r := by
  have rule (F : Family n) : F ∈ restrictedLayer n r (expected n r) ↔ Models F r :=
    restricted_mem.trans (v.2 F)
  unfold population
  split
  · next bound =>
    let W := (univ : Edge n).powersetCard (4*r-1)
    have eq : restrictedLayer n r (expected n r) = W.image (fun U => U.powersetCard r) := by
      ext F
      rw [rule,Models,if_pos bound,mem_image]
      constructor
      · rintro ⟨U,u,f⟩
        exact ⟨U,mem_powersetCard.mpr ⟨subset_univ _,u⟩,f.symm⟩
      · rintro ⟨U,u,f⟩
        exact ⟨U,(mem_powersetCard.mp u).2,f.symm⟩
    rw [eq,card_image_iff.mpr]
    · simp [W,card_powersetCard]
    intro S a T b eq'
    exact layers_injective (by omega : 0 < r) (by omega : r ≤ 4*r-1)
      (mem_powersetCard.mp a).2 (mem_powersetCard.mp b).2 eq'
  · next bound =>
    split
    · next early =>
      let W := (univ : Edge n).powersetCard 7
      have eq : restrictedLayer n r (expected n r) = W.image (fun S => council ∅ S r) := by
        ext F
        rw [rule,Models,if_neg bound,if_pos early,mem_image]
        constructor
        · rintro ⟨S,h,e⟩
          refine ⟨S,mem_powersetCard.mpr ⟨subset_univ _,h⟩,Finset.ext fun A => ?_⟩
          simp [e A,council_mem]
        · rintro ⟨S,h,rfl⟩
          exact ⟨_,(mem_powersetCard.mp h).2,fun A => by simp [council_mem]⟩
      rw [eq,card_image_iff.mpr]
      · simp [W,card_powersetCard]
      intro S a T b eq'
      have s : S.card=7 := (mem_powersetCard.mp a).2
      have t : T.card=7 := (mem_powersetCard.mp b).2
      exact council_unique (by omega : 2 ≤ r)
        (show r + (∅ : Edge n).card + T.card ≤ n by rw [card_empty];omega)
        (by omega) (s.trans t.symm) (by simp) eq'
    · next later =>
      have eq : restrictedLayer n r (expected n r) = allMixed n r := by
        ext F
        rw [rule,Models,if_neg bound,if_neg later,mixed_mem hr]
      exact (congrArg Finset.card eq).trans (mixed_count hr hn)

#print axioms count_restricted

end Four
