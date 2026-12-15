import Nombres
import CasosHM

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



def ShiftedMixed (n r : ℕ) :=
  ∀ F : Family n, Game F r → (outs F).Nonempty →
    star n r + 1 ≤ F.card + (n-(r+3)).choose (r-1) → Mixed F r

lemma Game.mixed_next {F : Family (n+1)} (G : Game F r) (cap : 4*r ≤ n+1)
    (lo : star (n+1) r + 1 ≤ F.card + (n+1-(r+3)).choose (r-1))
    (p : Mixed (part F false) r) : Mixed F r := by
  obtain ⟨L,c,E,s,h⟩ := p
  let f : Fin n ↪ Fin (n+1) := Fin.castSuccEmb
  have t := s.map f
  refine ⟨_,_,_,t,eq_of_subset_of_card_le ?_ ?_⟩
  · intro a ha
    have room : (insert (f c) ((L.map f) ∪ E.map f)).card + r + 1 ≤ n+1 := by
      have u := card_union_le (L.map f) (E.map f)
      rw [card_map,card_map,s.two] at u
      have v := card_insert_le (f c) (L.map f ∪ E.map f)
      have := s.ele;have := s.rank
      omega
    obtain ⟨b,hb,keep⟩ := G.use_deletion room ha
    rw [h] at hb
    exact hybrid_mem.mpr ⟨G.uniform _ ha,
      test_mono ((test_map f).mpr (hybrid_mem.mp hb).2) keep⟩
  · have := t.count (by have := s.rank;omega)
    omega

lemma mixed_next (cap : 4*(k+2) ≤ n+1) (hi : k+2+3 ≤ n)
    (base : ShiftedMixed n (k+2)) (link : Omit n (k+1) (k+2+3) 0) :
    ShiftedMixed (n+1) (k+2) := by
  intro F G ho q
  have G₀ : Game (part F false) (k+2) := by
    refine ⟨G.pos,part_shifted G.sh false,?_,part_free G cap false⟩
    intro a ha
    simpa [lifted] using G.uniform _ (mem_part.mp ha)
  have G₁ : Game (part F true) (k+1) := by
    refine ⟨by omega,part_shifted G.sh true,?_,part_free G cap true⟩
    intro a ha
    simpa [lifted] using G.uniform _ (mem_part.mp ha)
  have eo := G.deletion_out (by omega) ho
  have h1 : (part F true).card + (n-(k+2+3)).choose k ≤ star n (k+1) := by
    by_cases ne : (outs (part F true)).Nonempty
    · exact link _ G₁ ne
    · exact le_trans (Nat.add_le_add_left (Nat.choose_le_choose k (by omega)) _)
        (G.link_cost cap eo ne)
  have p := split_card F
  apply G.mixed_next cap q
  apply base _ G₀ eo
  change star (n+1) (k+2) + 1 ≤ F.card + (n+1-(k+2+3)).choose (k+1) at q
  rw [star_pascal (by omega),show n+1-(k+2+3) = n-(k+2+3)+1 by omega,
    Nat.choose_succ_succ,Nat.succ_eq_add_one,show k+1+1=k+2 from rfl] at q
  change star n (k+2)+1 ≤ (part F false).card + (n-(k+2+3)).choose (k+1)
  omega

lemma mixed_up {m : ℕ} (cap : 4*(k+2) ≤ m+1) (hi : k+2+3 ≤ m)
    (base : ShiftedMixed m (k+2)) (link : ∀ n ≥ m, Omit n (k+1) (k+2+3) 0) :
    ∀ n ≥ m, ShiftedMixed n (k+2) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ a ha ih => exact mixed_next (by omega) (by omega) ih (link a ha)

lemma mixed_base {b : ℕ} (hr : 3 ≤ k+1) (hn : 4*(k+1)+1 ≤ n)
    (total : b + (n-(k+1+3)).choose k < star n (k+1)+1)
    (many : ∀ F : Family n, Game F (k+1) → 2 ≤ (outs F).card → F.card ≤ b) :
    ShiftedMixed n (k+1) := by
  intro F G ho q
  apply G.single_outside hr hn ho _ q
  by_contra! h
  exact total.not_ge (q.trans (Nat.add_le_add_right (many _ G h) _))

theorem shifted_hm3 : ∀ n ≥ 16, ShiftedMixed n 3 := by
  exact mixed_up (k:=1) (by decide) (by decide) first_model3
    (fun _ hn => omit_raise (k:=0) (first_2 _ hn) (by omega))

#print axioms shifted_hm3

end Four
