import Rigidez
import TeoremaHM

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {F : Family n} {U V : Edge n} {ℓ cap : ℕ}

/-- An induced complete r-graph with at most ℓ holes. -/
def FewHoles (U : Edge n) (F : Family n) (r ℓ : ℕ) : Prop :=
  U.card = 4*r-1 ∧ F ⊆ U.powersetCard r ∧ (U.powersetCard r \ F).card ≤ ℓ

lemma FewHoles.forces (a : FewHoles U F r ℓ) (b : FewHoles V F r ℓ)
    (hr : 0 < r) (thin : ℓ < (4*r-2).choose (r-1)) : U = V := by
  obtain ⟨sz,s,m⟩ := a
  obtain ⟨tz,t,_⟩ := b
  apply eq_of_subset_of_card_le _ (by omega)
  intro x hx
  by_contra v
  have sm : F ⊆ (U.erase x).powersetCard r := by
    intro A ha
    obtain ⟨p,q⟩ := mem_powersetCard.mp (s ha)
    have w := (mem_powersetCard.mp (t ha)).1
    exact mem_powersetCard.mpr ⟨fun y hy => mem_erase.mpr
      ⟨fun e => v (e ▸ w hy),p hy⟩,q⟩
  have eq : (U.erase x).card = 4*r-2 := by
    have := card_erase_add_one hx
    omega
  have lim := card_le_card sm
  rw [card_powersetCard,eq] at lim
  rw [card_sdiff_of_subset s,card_powersetCard,sz] at m
  have pa : (4*r-1).choose r = (4*r-2).choose (r-1) + (4*r-2).choose r := by
    simpa only [Nat.succ_eq_add_one,Nat.sub_add_cancel hr,show 4*r-2+1 = 4*r-1 by omega] using
      (Nat.choose_succ_succ (4*r-2) (r-1))
  omega

lemma FewHoles.legal (a : FewHoles U F r ℓ) (hr : 3 ≤ r) (n0 : n = 4*r+1)
    (thin : ℓ < (4*r-4).choose r) : Legal F r ∧ LargeCover F := by
  obtain ⟨sz,sub,m⟩ := a
  have mod : Models (U.powersetCard r) r := by
    rw [Models,if_pos n0.le]
    exact ⟨U,sz,rfl⟩
  have L := (admissible_model hr (by omega) mod).1
  refine ⟨⟨fun _ h => L.unif _ (sub h),?_⟩,?_⟩
  · rintro ⟨M,p,q,d⟩
    exact L.free ⟨M,p.trans sub,q,d⟩
  · by_contra hb
    obtain ⟨C,c,h⟩ := (large_iff (by omega)).mp hb
    have missing : U.powersetCard r \ meetFamily C r ⊆ U.powersetCard r \ F := by
      intro A ha
      obtain ⟨ha,hb'⟩ := mem_sdiff.mp ha
      exact mem_sdiff.mpr ⟨ha,fun f => hb' (meet_mem.mpr ⟨L.unif _ ha,h _ f⟩)⟩
    have lb := (avoided_all C U r).trans ((card_le_card missing).trans m)
    rw [sz,c,show 4*r-1-3=4*r-4 by omega] at lb
    exact thin.not_ge lb

/-- All admissible families in the top interval, in both directions.
    The support is unique and the missing sets can be arbitrary. -/
theorem band_iff (H : Within n r cap) (h : Tight r ℓ) (hr : 3 ≤ r)
    (n0 : n = 4*r+1) (floor : (4*r-1).choose r = cap+1+ℓ)
    (thin : ℓ < (4*r-4).choose r) (thin' : ℓ < (4*r-2).choose (r-1)) :
    (Legal F r ∧ LargeCover F ∧ cap < F.card) ↔ ∃! U : Edge n, FewHoles U F r ℓ := by
  constructor
  · rintro ⟨L,large,high⟩
    obtain ⟨U,sz,sub⟩ := near_clique h (by omega) (by omega) floor.le H F L large high
    have inc : F ⊆ U.powersetCard r := fun _ ha =>
      mem_powersetCard.mpr ⟨sub _ ha,L.unif _ ha⟩
    have a : FewHoles U F r ℓ := by
      refine ⟨sz,inc,?_⟩
      rw [card_sdiff_of_subset inc,card_powersetCard,sz];omega
    exact ⟨U,a,fun _ b => b.forces a (by omega) thin'⟩
  · rintro ⟨U,a,_⟩
    obtain ⟨L,C⟩ := a.legal hr n0 thin
    obtain ⟨sz,sub,m⟩ := a
    refine ⟨L,C,?_⟩
    rw [card_sdiff_of_subset sub,card_powersetCard,sz] at m
    omega

#print axioms band_iff

end Four
