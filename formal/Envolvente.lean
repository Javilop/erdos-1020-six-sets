import Fraccional

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

/-- No order constraint. Each successful four-entry deadline list
    imposes exactly one constraint on its distinct entries. -/
structure Local (x : Edge n → ℝ) (r : ℕ) : Prop where
  range : ∀ a, a.card = r → 0 ≤ x a ∧ x a ≤ 1
  avoid : ∀ a b c d, a.card = r → b.card = r → c.card = r → d.card = r →
    Fits a b c d → 1 ≤ ∑ e ∈ ({a,b,c,d} : Family n), (1-x e)

def Later (A B : Edge n) : Prop := A.card = B.card ∧ ∀ t ≤ n, occ A t ≤ occ B t

/-- Maximize at each point over the sets later in the shift order.
    Collisions in the image are harmless: deficits are nonnegative. -/
theorem envelope (G : Local x r) :
    ∃ y : Edge n → ℝ, Feasible y r ∧ ∀ A, x A ≤ y A := by
  classical
  have pick (A : Edge n) : ∃ B, Later B A ∧ ∀ C, Later C A → x C ≤ x B := by
    let W := (univ : Family n).filter (fun C => Later C A)
    have ne : W.Nonempty := ⟨A,mem_filter.mpr ⟨mem_univ _,rfl,fun _ _ => le_rfl⟩⟩
    obtain ⟨B,h,q⟩ := W.exists_max_image x ne
    exact ⟨B,(mem_filter.mp h).2,fun C a => q C (mem_filter.mpr ⟨mem_univ _,a⟩)⟩
  choose f step best using pick
  have sz (A : Edge n) (ha : A.card = r) := (step A).1.trans ha
  refine ⟨fun A => x (f A),?_,fun A => best A A ⟨rfl,fun _ _ => le_rfl⟩⟩
  constructor
  · intro a ha
    exact G.range _ (sz a ha)
  · intro a b ha hb e
    exact best b (f a) ⟨(sz _ ha).trans hb.symm,fun t ht =>
      ((step a).2 t ht).trans (e t ht)⟩
  · intro a b c d ha hb hc hd h
    have e : Fits (f a) (f b) (f c) (f d) := by
      intro t ht
      exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        ((step a).2 t ht) ((step b).2 t ht)) ((step c).2 t ht)) ((step d).2 t ht)) (h t ht)
    have c0 := G.avoid _ _ _ _ (sz _ ha) (sz _ hb) (sz _ hc) (sz _ hd) e
    let W : Family n := {a,b,c,d}
    have im : ({f a,f b,f c,f d} : Family n) = W.image f := by simp [W]
    rw [im] at c0
    refine c0.trans (sum_image_le_of_nonneg ?_)
    intro A a0
    obtain ⟨B,b0,rfl⟩ := mem_image.mp a0
    have u : B.card = r := by
      simp only [W,mem_insert,mem_singleton] at b0
      rcases b0 with rfl|rfl|rfl|rfl <;> assumption
    exact sub_nonneg.mpr (G.range _ (sz B u)).2

theorem local_stability (hr : 3 ≤ r) (hr' : r ≤ 6) (hn : 4*r+1 ≤ n) :
    ∀ x : Edge n → ℝ, Local x r →
    199 * size x r + 2 * size (exterior x) r ≤ 199 * (star n r:ℝ) := by
  intro x G
  obtain ⟨y,h,le⟩ := envelope G
  have both : size x r ≤ size y r := sum_le_sum fun A _ => le A
  have more : size (exterior x) r ≤ size (exterior y) r := by
    apply sum_le_sum
    intro A _
    unfold exterior
    split
    · exact le _
    · exact le_rfl
  linarith only [real_stability hr hr' hn y h,both,more]

#print axioms Four.LP.envelope
#print axioms Four.LP.local_stability

end LP

end Four
