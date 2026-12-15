import CosteReal

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

variable {X : Edge (n+1) → ℝ} {j : Bool}

lemma lifted_inj (j : Bool) : Function.Injective (lifted (n:=n) j) := by
  intro A B e
  ext i
  rw [← lower_in (b:=j),← lower_in (a:=B) (b:=j),e]

lemma cut_last (A : Edge n) (j : Bool) {t : ℕ} (ht : t ≤ n) :
    cut (lifted j A) t = (cut A t).map Fin.castSuccEmb := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    simp [cut,not_lt.mpr ht]
  | cast i =>
    have e : i.castSucc ∈ (cut A t).map Fin.castSuccEmb ↔ i ∈ cut A t := mem_map' Fin.castSuccEmb
    rw [e]
    simp only [cut,mem_filter,lower_in,Fin.val_castSucc]

lemma early_occ (A : Edge n) (j : Bool) {t : ℕ} (ht : t ≤ n) :
    occ (lifted j A) t = occ A t := by
  rw [occ,cut_last A j ht,card_map];rfl

lemma full_occ (A : Edge n) : occ A n = A.card := by
  have f : cut A n = A := filter_true_of_mem (fun i _ => i.isLt)
  rw [occ,f]

lemma Feasible.restrict (G : Feasible X r) (cap : 4*r ≤ n+1)
    (j : Bool) (eq : ∀ a : Edge n, a.card = k → (lifted j a).card = r) :
    Feasible (fun A => X (lifted j A)) k := by
  constructor
  · intro a ha
    exact G.range _ (eq a ha)
  · intro a b ha hb earlier
    apply G.order _ _ (eq a ha) (eq b hb)
    intro t ht
    by_cases sm : t ≤ n
    · rw [early_occ a j sm,early_occ b j sm]
      exact earlier t sm
    · rw [show t=n+1 by omega,full_occ,full_occ,eq a ha,eq b hb]
  · intro a b c d ha hb hc hd h
    have e : Fits (lifted j a) (lifted j b) (lifted j c) (lifted j d) := by
      intro t ht
      by_cases sm : t ≤ n
      · rw [early_occ a j sm,early_occ b j sm,early_occ c j sm,early_occ d j sm]
        exact h t sm
      · rw [show t=n+1 by omega,full_occ,full_occ,full_occ,full_occ,eq a ha,eq b hb,eq c hc,eq d hd]
        omega
    have f := G.avoid _ _ _ _ (eq a ha) (eq b hb) (eq c hc) (eq d hd) e
    have u : ({lifted j a,lifted j b,lifted j c,lifted j d} : Family (n+1)) =
        ({a,b,c,d} : Family n).image (lifted j) := by simp
    rw [u,sum_image (lifted_inj j).injOn] at f
    exact f

lemma layer_split :
    layer (n+1) (r+1) =
      (layer n (r+1)).image (lifted false) ∪ (layer n r).image (lifted true) := by
  ext B
  simp only [layer,mem_powersetCard,subset_univ,true_and,mem_union,mem_image]
  constructor
  · intro h
    let a : Edge n := univ.filter (fun i => i.castSucc ∈ B)
    have h1 (j : Bool) (p : Fin.last n ∈ B ↔ j = true) : lifted j a = B := by
      ext t
      induction t using Fin.lastCases with
      | last => cases j <;> simp [lifted,p]
      | cast i => rw [lower_in]; simp [a]
    by_cases b : Fin.last n ∈ B
    · have eq := h1 true (by simp [b])
      rw [← eq] at h
      exact Or.inr ⟨a,by simpa [lifted] using h,eq⟩
    · have eq := h1 false (by simp [b])
      rw [← eq] at h
      exact Or.inl ⟨a,by simpa [lifted] using h,eq⟩
  · rintro (⟨a,ha,rfl⟩|⟨a,ha,rfl⟩) <;> simp [lifted,ha]

lemma size_split (X : Edge (n+1) → ℝ) :
    size X (r+1) = size (fun A => X (lifted false A)) (r+1) +
      size (fun A => X (lifted true A)) r := by
  have d : Disjoint ((layer n (r+1)).image (lifted false)) ((layer n r).image (lifted true)) := by
    refine disjoint_left.mpr ?_
    intro A a b
    obtain ⟨B,_,rfl⟩ := mem_image.mp a
    obtain ⟨C,_,q⟩ := mem_image.mp b
    have u : Fin.last n ∈ lifted false B := by rw [← q];simp [lifted]
    simp [lifted] at u
  unfold size
  rw [layer_split,sum_union d,sum_image (lifted_inj false).injOn,sum_image (lifted_inj true).injOn]

theorem real_step (hn : 3 ≤ n) (cap : 4*(r+1) ≤ n+1)
    (del : StableReal n (r+1)) (link : StableReal n r) : StableReal (n+1) (r+1) := by
  intro X G
  have d := del _ (G.restrict cap false (by intro a h;simp [lifted,h]))
  have l := link _ (G.restrict cap true (by intro a h;simp [lifted,h]))
  have ident (j : Bool) :
      (fun A : Edge n => exterior X (lifted j A)) = exterior (fun A => X (lifted j A)) := by
    funext a
    simp only [exterior,early_occ a j hn]
  rw [size_split,size_split (exterior X),ident,ident,star_pascal hn,Nat.cast_add]
  linarith

#print axioms Four.LP.real_step

end LP

end Four
