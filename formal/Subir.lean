import Recorte

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


/-- Deficit bound for shifted families containing an exterior member.
    Writing a sum avoids truncated subtraction. -/
def Omit (n r m d : ℕ) : Prop :=
  ∀ F : Family n, Game F r → (outs F).Nonempty →
    F.card + (n-m).choose (r-1) ≤ star n r + d

variable {m d : ℕ}

lemma omit_succ (cap : 4*(k+2) ≤ n+1) (hm : k+2+3 ≤ m) (hi : m ≤ n)
    (base : Omit n (k+2) m d) (link : Omit n (k+1) m 0) : Omit (n+1) (k+2) m d := by
  intro F G ho
  have G₀ : Game (part F false) (k+2) := by
    refine ⟨G.pos,part_shifted G.sh false,?_,part_free G cap false⟩
    intro a ha
    simpa [lifted] using G.uniform _ (mem_part.mp ha)
  have G₁ : Game (part F true) (k+1) := by
    refine ⟨by omega,part_shifted G.sh true,?_,part_free G cap true⟩
    intro a ha
    simpa [lifted] using G.uniform _ (mem_part.mp ha)
  have eo := G.deletion_out (by omega) ho
  have h0 := base _ G₀ eo
  have h1 : (part F true).card + (n-m).choose k ≤ star n (k+1) := by
    by_cases ne : (outs (part F true)).Nonempty
    · exact link _ G₁ ne
    · exact le_trans (Nat.add_le_add_left (Nat.choose_le_choose k (by omega)) _)
        (G.link_cost cap eo ne)
  have p := split_card F
  change F.card + (n+1-m).choose (k+1) ≤ star (n+1) (k+2) + d
  change (part F false).card + (n-m).choose (k+1) ≤ star n (k+2) + d at h0
  rw [star_pascal (by omega),show n+1-m = n-m+1 by omega,Nat.choose_succ_succ]
  rw [Nat.succ_eq_add_one, show k+1+1=k+2 from rfl]
  omega

lemma omit_up {l : ℕ} (cap : 4*(k+2) ≤ l+1) (hm : k+2+3 ≤ m) (hi : m ≤ l)
    (base : Omit l (k+2) m d) (link : ∀ n ≥ l, Omit n (k+1) m 0) :
    ∀ n ≥ l, Omit n (k+2) m d := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ a ha ih => exact omit_succ (by omega) hm (by omega) ih (link a ha)

lemma omit_raise (h : Omit n (k+2) m 1) (hi : m+1+k ≤ n) :
    Omit n (k+2) (m+1) 0 := by
  intro F G ho
  have u := h F G ho
  change F.card + (n-m).choose (k+1) ≤ star n (k+2) + 1 at u
  rw [show n-m = n-(m+1)+1 by omega,Nat.choose_succ_succ,Nat.succ_eq_add_one] at u
  have p := Nat.choose_pos (show k ≤ n-(m+1) by omega)
  change F.card + (n-(m+1)).choose (k+1) ≤ star n (k+2) + 0
  omega

lemma omit_one (_hn : 3 ≤ n) : Omit n 1 m 0 := by
  intro F G ho
  obtain ⟨a,ha⟩ := ho
  obtain ⟨am,ao⟩ := mem_filter.mp ha
  apply False.elim
  apply G.no4 am am am am
  intro t _
  by_cases sm : t ≤ 3
  · have h0 := (empty_prefix a t).mpr fun x hx =>
      sm.trans ((empty_prefix a 3).mp ao x hx)
    omega
  · have h1 := (occ_cap a t).trans (G.uniform _ am).le
    omega

theorem omit_base (hn : 4*(k+1) ≤ n)
    (many : ∀ F : Family n, Game F (k+1) → 2 ≤ (outs F).card →
      F.card + (n-(k+1+3)).choose k ≤ star n (k+1) + 1) :
    Omit n (k+1) (k+1+3) 1 := by
  intro F G ho
  by_cases h : 2 ≤ (outs F).card
  · exact many F G h
  · have p := G.outside_cost hn ho
    rw [Nat.sub_sub] at p
    exact p.trans (Nat.add_le_add_left (by omega) _)

end Four
