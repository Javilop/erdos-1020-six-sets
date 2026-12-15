import Nucleo

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}

variable {F : Family n}

lemma large_iff (hn : 3 ≤ n) : ¬LargeCover F ↔ ∃ C : Edge n, C.card = 3 ∧ Hits F C := by
  constructor
  · intro h
    unfold LargeCover at h
    push Not at h
    obtain ⟨B,hb,H⟩ := h
    obtain ⟨C,sub,_,c⟩ := exists_subsuperset_card_eq (subset_univ B) hb (by simpa)
    exact ⟨C,c,fun a ha dis => H a ha (Disjoint.mono_right sub dis)⟩
  · rintro ⟨C,c,h⟩ he
    exact he C c.le h

lemma nontrivial_lt (hn : r+3 ≤ n) (hr : 0 < r)
    (S : Stable n r) (L : Legal F r) (H : LargeCover F) :
    F.card < star n r := by
  obtain ⟨G,sz,hg,ne⟩ := shifted_nontrivial hn hr L H
  have pos := card_pos.mpr ne
  have h := S G hg
  omega

/-- Unique extremizers up to the choice of three centres, without any
    assumption on the labelling of the underlying ground set. -/
theorem only_stars (hn : r+3 ≤ n) (hr : 0 < r) (S : Stable n r)
    (u : ∀ a ∈ F, a.card = r) (f : ¬HasMatching F 4) :
    F.card = star n r ↔ ∃ C : Edge n, C.card = 3 ∧ F = meetFamily C r := by
  constructor
  · intro h
    have hc : ¬LargeCover F := fun c => (nontrivial_lt hn hr S ⟨u,f⟩ c).ne h
    obtain ⟨C,c,cov⟩ := (large_iff (by omega)).mp hc
    exact ⟨C,c,full_if_covered u c cov h⟩
  · rintro ⟨C,c,rfl⟩
    exact meet_count c

theorem extremizers5 (hn : 21 ≤ n)
    (u : ∀ a ∈ F, a.card = 5) (f : ¬HasMatching F 4) :
    F.card = n.choose 5 - (n-3).choose 5 ↔
      ∃ C : Finset (Fin n), C.card = 3 ∧
        ∀ a : Finset (Fin n), a ∈ F ↔ a.card = 5 ∧ ¬Disjoint a C := by
  change F.card = star n 5 ↔ _
  rw [only_stars (r := 5) (by omega) (by decide) (stable5 _ hn) u f]
  simp only [Finset.ext_iff,meet_mem]

theorem distance5 (hn : 21 ≤ n) (G : Game F 5) :
    distance F (meetFamily (segment n 3) 5) + 200 * F.card ≤ 200 * star n 5 :=
  dist_bound (by omega) (stable5 _ hn) G

#print axioms only_stars
#print axioms extremizers5
#print axioms distance5
end Four
