import TripleReal
import BasesReales

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

lemma carry (_hm : 3 ≤ m) (hc : 4*(r+1) ≤ m+1)
    (base : StableReal m (r+1)) (link : ∀ n ≥ m, StableReal n r) :
    ∀ n ≥ m, StableReal n (r+1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ k hk hi => exact real_step (by omega) (by omega) hi (link k hk)

theorem real_stability (hr : 3 ≤ r) (hr' : r ≤ 6) (hn : 4*r+1 ≤ n) : StableReal n r := by
  have two : ∀ u ≥ 13, StableReal u 2 :=
    carry (by decide) (by decide) stable_base2 (fun n hn => base1 (by omega))
  have three : ∀ u ≥ 13, StableReal u 3 :=
    carry (by decide) (by decide) stable_base3 two
  have four : ∀ u ≥ 17, StableReal u 4 :=
    carry (by decide) (by decide) stable_base4 (fun n hn => three n (by omega))
  have five : ∀ u ≥ 21, StableReal u 5 :=
    carry (by decide) (by decide) stable_base5 (fun n hn => four n (by omega))
  have six : ∀ u ≥ 25, StableReal u 6 :=
    carry (by decide) (by decide) stable_base6 (fun n hn => five n (by omega))
  interval_cases r
  · exact three n hn
  · exact four n hn
  · exact five n hn
  · exact six n hn

#print axioms Four.LP.real_stability

end LP

end Four
