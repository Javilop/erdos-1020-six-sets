import Margen
import Induccion

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}

lemma empty_prefix (a : Edge n) (t : ℕ) :
    occ a t = 0 ↔ ∀ x ∈ a, t ≤ x.val := by
  simp [occ,cut,Finset.filter_eq_empty_iff]

lemma outs_part (F : Family (n+1)) (b : Bool) (hn : 3 ≤ n) :
    outs (part F b) = part (outs F) b := by
  ext a
  simp only [outs,mem_filter,mem_part,empty_prefix]
  apply and_congr_right
  intro _
  constructor
  · intro h x
    induction x using Fin.lastCases with
    | last => intro _; exact hn
    | cast i => simpa only [lower_in,Fin.val_castSucc] using h i
  · intro h x hx
    exact h x.castSucc (lower_in.mpr hx)

lemma lifted_replace (a : Edge n) (b : Bool) (i j : Fin n) :
    lifted b (insert i (a.erase j)) = insert i.castSucc ((lifted b a).erase j.castSucc) := by
  ext x
  induction x using Fin.lastCases with
  | last =>
    have ne (v : Fin n) : Fin.last n ≠ v.castSucc :=
      fun h => v.isLt.ne (congrArg Fin.val h.symm)
    cases b <;> simp [lifted,ne]
  | cast t => simp only [lower_in,mem_insert,mem_erase,Fin.castSucc_inj,ne_eq]

lemma part_shifted {F : Family (n+1)} (sh : IsLeftShifted F) (b : Bool) :
    IsLeftShifted (part F b) := by
  intro i j ij e he hj hi
  rw [mem_part,lifted_replace]
  exact sh i.castSucc j.castSucc (by simpa) _ (mem_part.mp he)
    (lower_in.mpr hj) (by rwa [lower_in])

lemma stable_step (hn : 3 ≤ n) (hr : 0 < r) (cap : 4*(r+1) ≤ n+1)
    (base : Stable n (r+1)) (link : Stable n r) : Stable (n+1) (r+1) := by
  intro F G
  have G₀ : Game (part F false) (r+1) := by
    refine ⟨G.pos,part_shifted G.sh false,?_,part_free G cap false⟩
    intro a ha
    simpa [lifted] using G.uniform _ (mem_part.mp ha)
  have G₁ : Game (part F true) r := by
    refine ⟨hr,part_shifted G.sh true,?_,part_free G cap true⟩
    intro a ha
    simpa [lifted] using G.uniform _ (mem_part.mp ha)
  have i0 := base _ G₀
  have i1 := link _ G₁
  rw [outs_part _ _ hn] at i0 i1
  rw [star_pascal hn]
  have sf := split_card F
  have so := split_card (outs F)
  omega

lemma spread {m : ℕ} (hm : 3 ≤ m) (hr : 0 < r) (hc : 4*(r+1) ≤ m+1)
    (base : Stable m (r+1)) (link : ∀ n ≥ m, Stable n r) :
    ∀ n ≥ m, Stable n (r+1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ k hk hi => exact stable_step (hm.trans hk) hr (by omega) hi (link k hk)

lemma singleton_margin (hn : 3 ≤ n) : Stable n 1 := by
  intro F G
  have id : outs F = ∅ := by
    by_contra hb
    obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hb
    obtain ⟨h,ho⟩ := mem_filter.mp he
    apply G.free
    apply schedule G.sh G.pos G.uniform (fun _ => e) (fun _ => h)
    intro t _
    by_cases small : t ≤ 3
    · have h0 := (empty_prefix e t).mpr (fun x hx =>
        small.trans ((empty_prefix e 3).mp ho x hx))
      simp [h0]
    · have h1 : occ e t ≤ 1 := by
        rw [← G.uniform e h]
        exact card_filter_le _ _
      simp
      omega
  rw [id,card_empty]
  have h := singles hn F G.uniform G.free
  omega

#print axioms stable_step
end Four
