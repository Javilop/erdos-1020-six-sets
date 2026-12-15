import Numero

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


variable {L M E D A B S T : Edge n} {c d i j : Fin n} {F : Family n}

noncomputable def ordinaryLayer (n r : ℕ) : Finset (Family n) := by
  classical
  exact univ.filter (fun F : Family n => Legal F r ∧ F.card = target n r)

lemma ordinary_mem : F ∈ ordinaryLayer n r ↔ Legal F r ∧ F.card = target n r := by
  classical
  simp [ordinaryLayer]

lemma meetFamily_good (s : S.card = 3) : Legal (meetFamily S r) r := by
  refine ⟨fun _ h => (meet_mem.mp h).1,?_⟩
  rintro ⟨M,sub,sz,dis⟩
  have ds : (↑M : Set (Edge n)).PairwiseDisjoint (fun a => a ∩ S) := by
    intro a ha b hb ne
    exact Disjoint.mono inter_subset_left inter_subset_left (dis ha hb ne)
  have inc : M.biUnion (fun a => a ∩ S) ⊆ S := by
    intro x h
    obtain ⟨a,_,he⟩ := mem_biUnion.mp h
    exact (mem_inter.mp he).2
  have small : M.card ≤ S.card := by
    calc
      _ = ∑ _ ∈ M, (1:ℕ) := by simp
      _ ≤ ∑ a ∈ M, (a ∩ S).card := sum_le_sum fun _ ha =>
        card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (meet_mem.mp (sub ha)).2)
      _ = _ := (card_biUnion ds).symm
      _ ≤ _ := card_le_card inc
  omega

lemma meetFamily_unique (hr : 0 < r) (hn : r+3 ≤ n) (s : S.card = 3) (t : T.card = 3)
    (eq : meetFamily S r = meetFamily T r) : S = T := by
  apply eq_of_subset_of_card_le _ (by omega)
  intro x hx
  by_contra no
  obtain ⟨B,h,ds,b⟩ := grow (r:=r) (A:={x}) (U:=T)
    (by rw [card_singleton];omega) (by simpa using no) (by omega)
  have m : B ∈ meetFamily S r :=
    meet_mem.mpr ⟨b,not_disjoint_iff.mpr ⟨x,h (mem_singleton_self _),hx⟩⟩
  rw [eq] at m
  exact (meet_mem.mp m).2 ds

theorem count_ordinary (hr : 3 ≤ r) (hr' : r ≤ 6) (n : ℕ) :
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
    obtain ⟨F,u,f,b⟩ := (ordinary hr hr' n).1.2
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
        obtain ⟨S,s,f⟩ := (ordinary_equality hr hr' (by omega) F h).mp e
        exact ⟨S,mem_powersetCard.mpr ⟨subset_univ _,s⟩,f.symm⟩
      · rintro ⟨S,s,rfl⟩
        exact ⟨meetFamily_good (mem_powersetCard.mp s).2,meet_count (mem_powersetCard.mp s).2⟩
    rw [answer,card_image_iff.mpr,if_neg eq]
    · simp [W,card_powersetCard]
    intro S a T b f
    exact meetFamily_unique (by omega : 0 < r) (by omega)
      (mem_powersetCard.mp a).2 (mem_powersetCard.mp b).2 f

#print axioms count_ordinary

end Four
