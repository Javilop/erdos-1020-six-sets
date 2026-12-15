import Todas
import Articulo
import Cuentas

open Finset Erdos1020Proof
namespace Four.Next
variable {n r k j m : ℕ}
set_option maxHeartbeats 1200000
set_option Elab.async false

/-- The nontrivial threshold is strictly above the double-count threshold.
    It suffices to use the Hilton--Milner example, even when it loses. -/
theorem threshold_separation (hr : 2 ≤ r) (hn : r+3 ≤ n)
    (v : NontrivialValue n r k) :
    star n r < k + (n-4).choose (r-1) := by
  cases r with
  | zero => omega
  | succ a =>
    obtain ⟨F,L,H,e⟩ := lower_hm (k:=a) (n:=n) (by omega) (by omega)
    have upper := v.1 F L H
    have le := Nat.choose_le_choose a (show n-(a+1+3) ≤ n-4 by omega)
    rw [Nat.succ_sub_one]
    omega

/-- For every rank covered by the paper and every ground set, count all
    families down to and including the entire first nontrivial layer. -/
theorem through_first (hr : 3 ≤ r) (hu : r ≤ 6) (hn : 4*r ≤ n)
    (hm : expected n r ≤ m) :
    (allAt n r m).card = n.choose 3 * (star n r).choose m +
      if m = expected n r then population n r else 0 := by
  have v := restricted_matching hr hu hn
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

lemma threshold_extra (hr : 3 ≤ r) (hu : r ≤ 6) :
    star (4*r+1) r + width r <
    (4*r-1).choose r + (4*r+1-4).choose (r-1) := by
  interval_cases r <;> decide +kernel

#print axioms threshold_separation
#print axioms through_first
#print axioms threshold_extra
end Four.Next
