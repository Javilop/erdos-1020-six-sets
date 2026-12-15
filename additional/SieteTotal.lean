import RangoSiete
import PrimerUmbral

open Finset Erdos1020Proof
namespace Four.Next
variable {n d m r : ℕ} {F : Family n}
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem seven_max35 (hn : 35 ≤ n) : Sharp n 7 (star n 7) := by
  refine ⟨?_,lowerStar (by omega) _⟩
  intro F u f
  by_cases h : LargeCover F
  · have t := seven_close hn ⟨u,f⟩ h
    omega
  obtain ⟨C,c,g⟩ := (large_iff (by omega)).mp h
  have inc : F ⊆ meetFamily C 7 := fun a ha => meet_mem.mpr ⟨u _ ha,g _ ha⟩
  exact (card_le_card inc).trans_eq (meet_count c)

theorem seven_free35 (hn : 35 ≤ n) :
    Erdos1020.f n 7 4 = n.choose 7 - (n-3).choose 7 :=
  as_in_FC (seven_max35 hn)

theorem seven_extremizers35 (hn : 35 ≤ n) (L : Legal F 7) :
    F.card = star n 7 ↔ ∃ C : Edge n, C.card = 3 ∧ F = meetFamily C 7 := by
  constructor
  · intro h
    have hc : ¬LargeCover F := by
      intro t
      have u := seven_close hn L t
      omega
    obtain ⟨C,c,g⟩ := (large_iff (by omega)).mp hc
    exact ⟨C,c,full_if_covered L.unif c g h⟩
  · rintro ⟨C,c,rfl⟩
    exact meet_count c

theorem through_restricted (hr : 3 ≤ r) (v : Restricted n r) (hn : 4*r ≤ n)
    (hm : expected n r ≤ m) :
    (allAt n r m).card = n.choose 3 * (star n r).choose m +
      if m = expected n r then population n r else 0 := by
  have t := threshold_separation (by omega) (by omega) v.1
  rw [split_count (r:=r) (by omega) (by omega) (by omega)]
  by_cases eq : m = expected n r
  · rw [if_pos eq,eq,count_restricted hr hn v]
  have z : restrictedLayer n r m = ∅ := by
    apply eq_empty_of_forall_notMem
    intro F h
    obtain ⟨L,Q,sz⟩ := restricted_mem.mp h
    have := v.1.1 F L Q
    omega
  rw [if_neg eq,z,card_empty]


theorem seven_total (hn : 44 ≤ n) (hm : expected n 7 ≤ m) :
    (allAt n 7 m).card = n.choose 3 * (star n 7).choose m +
      if m = expected n 7 then population n 7 else 0 :=
  through_restricted (by decide) (hm_seven hn) (by omega) hm

theorem seven_total35 (h : Claim 29 7 909784) (hn : 35 ≤ n) (hm : expected n 7 ≤ m) :
    (allAt n 7 m).card = n.choose 3 * (star n 7).choose m +
      if m = expected n 7 then population n 7 else 0 :=
  through_restricted (by decide) (hm_seven_from_35 h hn) (by omega) hm

#print axioms seven_max35
#print axioms seven_free35
#print axioms seven_extremizers35
#print axioms through_restricted
#print axioms seven_total
#print axioms seven_total35
end Four.Next
