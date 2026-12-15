import CotaBase
import NumeroOrdinario

open Finset Erdos1020Proof
namespace Four.Next
variable {n : ℕ}
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem seven_target (v : Base29 1) (n : ℕ) : Sharp n 7 (target n 7) := by
  unfold target
  split
  · next h => exact small h
  split
  · next h => rw [← h];exact kleitman (by omega) h.symm
  exact sharp_bound v (by omega)

theorem seven_count_aux {r : ℕ} (hr : 3 ≤ r) (n : ℕ)
    (value : Sharp n r (target n r))
    (shape : 4*r+1 ≤ n → ∀ A : Family n, Legal A r → A.card = star n r →
      ∃ C : Edge n, C.card = 3 ∧ A = meetFamily C r) :
    (ordinaryLayer n r).card =
      if n < 4*r then 1 else if n = 4*r then n else n.choose 3 := by
  by_cases lt : n < 4*r
  · have full {F : Family n} (m : F ∈ ordinaryLayer n r) :
        F = (univ : Edge n).powersetCard r := by
      obtain ⟨h,s⟩ := ordinary_mem.mp m
      rw [target,if_pos lt] at s
      exact eq_of_subset_of_card_le (fun a ha =>
        mem_powersetCard.mpr ⟨subset_univ _,h.unif _ ha⟩)
        (by rw [card_powersetCard,card_univ,Fintype.card_fin,s])
    obtain ⟨F,u,f,b⟩ := value.2
    have m : F ∈ ordinaryLayer n r := ordinary_mem.mpr ⟨⟨u,f⟩,b⟩
    rw [if_pos lt]
    exact card_eq_one.mpr ⟨F,Finset.ext fun A => Iff.trans
      ⟨fun h => (full h).trans (full m).symm,fun h => h.symm ▸ m⟩ mem_singleton.symm⟩
  rw [if_neg lt]
  by_cases eq : n = 4*r
  · let W := (univ : Edge n).powersetCard (n-1)
    have answer : ordinaryLayer n r = W.image (fun U => U.powersetCard r) := by
      ext F
      rw [ordinary_mem,mem_image,target,if_neg lt,if_pos eq,← eq]
      constructor
      · rintro ⟨h,e⟩
        obtain ⟨S,s,f⟩ := boundary_clique (by omega) eq.symm h e
        exact ⟨S,mem_powersetCard.mpr ⟨subset_univ _,s⟩,f.symm⟩
      · rintro ⟨S,s,rfl⟩
        have h : S.card = n-1 := (mem_powersetCard.mp s).2
        have model : Models (S.powersetCard r) r := by
          rw [Models,if_pos (show n ≤ 4*r+1 by omega)]
          exact ⟨S,by omega,rfl⟩
        exact ⟨(admissible_model hr eq.ge model).1,by rw [card_powersetCard,h]⟩
    rw [answer,card_image_iff.mpr,if_pos eq]
    · unfold W
      rw [card_powersetCard,card_univ,Fintype.card_fin,Nat.choose_symm (by omega : 1 ≤ n),
        Nat.choose_one_right]
    intro S a T b f
    exact layers_injective (by omega : 0 < r) (by omega : r ≤ n-1)
      (mem_powersetCard.mp a).2 (mem_powersetCard.mp b).2 f
  · let W := (univ : Edge n).powersetCard 3
    have answer : ordinaryLayer n r = W.image (fun U => meetFamily U r) := by
      ext F
      rw [ordinary_mem,mem_image,target,if_neg lt,if_neg eq]
      constructor
      · rintro ⟨h,e⟩
        obtain ⟨S,s,f⟩ := shape (by omega) F h e
        exact ⟨S,mem_powersetCard.mpr ⟨subset_univ _,s⟩,f.symm⟩
      · rintro ⟨S,s,rfl⟩
        exact ⟨meetFamily_good (mem_powersetCard.mp s).2,meet_count (mem_powersetCard.mp s).2⟩
    rw [answer,card_image_iff.mpr,if_neg eq]
    · simp [W,card_powersetCard]
    intro S a T b f
    exact meetFamily_unique (by omega : 0 < r) (by omega)
      (mem_powersetCard.mp a).2 (mem_powersetCard.mp b).2 f

theorem seven_count (v : Base29 1) (n : ℕ) :
    (ordinaryLayer n 7).card =
      if n < 28 then 1 else if n = 28 then n else n.choose 3 :=
  seven_count_aux (by decide) n (seven_target v n) fun hn _ L => (seven_shapes v hn L).mp

theorem seven_restricted_exact (v : Base29 1) (hn : 35 ≤ n) : Restricted n 7 := by
  refine seven_restricted (by omega) (sustain v n (by omega)) ?_
  exact le_trans (b:=Nat.choose 24 5) (by decide +kernel) (Nat.choose_le_choose _ (by omega))

theorem seven_hm_value (v : Base29 1) (hn : 35 ≤ n) :
    NontrivialValue n 7 (n.choose 7 - (n-3).choose 7 + 1 - (n-10).choose 6) := by
  have t := (seven_restricted_exact v hn).1
  rw [expected,if_neg (by omega),if_neg (by omega)] at t
  exact t

#print axioms seven_target
#print axioms seven_count
#print axioms seven_restricted_exact
#print axioms seven_hm_value
end Four.Next
