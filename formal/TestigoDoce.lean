import CasiCompleta

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

namespace Twelve

def valPt (i : Fin 12) := if i.val < 3 then 0 else if i.val < 7 then 1 else 2
def grade (A : Edge 12) := ∑ i ∈ A, valPt i
def sixths (A : Edge 12) :=
  if (11 : Fin 12) ∈ A ∧ occ A 3 = 0 ∧ occ A 7 ≤ 1 then 0 else min 6 (8-grade A)
noncomputable def model (A : Edge 12) : ℝ := (sixths A:ℝ)/6

lemma tcap (A : Edge 12) : sixths A ≤ 6 := by
  unfold sixths
  split
  · exact Nat.zero_le _
  · exact min_le_left _ _

lemma slope_bound {A : Edge 12} (a : A.card = 3) : sixths A + grade A ≤ 8 := by
  have t (i : Fin 12) : valPt i ≤ 2 := by unfold valPt;split_ifs <;> decide
  have h := sum_le_card_nsmul A valPt 2 (fun i _ => t i)
  rw [a,smul_eq_mul] at h
  have b : grade A ≤ 6 := h
  unfold sixths
  split <;> omega

lemma numerical :
    (∑ A ∈ interiorLayer (11:Fin 12) 3, (6-sixths A)) = 224 ∧
    (∑ A ∈ throughLayer (11:Fin 12) 3, sixths A) = 150 := by
  decide +kernel

theorem feasible : PartitionTests model 3 := by
  constructor
  · intro A _
    unfold model
    have l : (sixths A:ℝ) ≤ 6 := by exact_mod_cast tcap A
    constructor
    · positivity
    · linarith
  · intro Z h q
    have p : (11 : Fin 12) ∈ Z := full_quiet (r:=3) (by decide) (by decide) (by decide) h q
    have t := q 3 (by decide)
    have u := q 7 (by decide)
    rw [model,sixths,if_pos ⟨p,by omega,by omega⟩,Nat.cast_zero,zero_div]
  · intro V h d
    have cnt : (univ.biUnion V).card = 12 := by
      rw [card_biUnion (fun _ _ _ _ ne => d _ _ ne),sum_const_nat (fun i _ => h i),
        card_univ,Fintype.card_fin]
    have eq : univ.biUnion V = univ := eq_univ_of_card _ (by rw [cnt,Fintype.card_fin])
    have all : ∑ i : Fin 12, valPt i = 14 := by decide +kernel
    have tot : (∑ i, grade (V i)) = 14 := by
      unfold grade
      rw [← sum_biUnion (fun _ _ _ _ ne => d _ _ ne),eq,all]
    have l := sum_le_sum (s:=univ) (fun i _ => slope_bound (h i))
    rw [sum_add_distrib,tot,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at l
    have z : (∑ i, (sixths (V i):ℝ)) ≤ 18 := by
      exact_mod_cast (show ∑ i, sixths (V i) ≤ 18 by omega)
    rw [Fin.sum_univ_four] at z ⊢
    unfold model
    linarith only [z]

lemma witness :
    0 < ((12-1:ℕ).choose 3:ℝ) - size model 3 ∧
    (∑ A ∈ layer 12 3, |model A - initial (12-1) A|) =
      (187/37)*(((12-1:ℕ).choose 3:ℝ)-size model 3) := by
  have e : (∑ A ∈ throughLayer (11:Fin 12) 3, (sixths A:ℝ)) = 150 := by
    exact_mod_cast numerical.2
  have y : (∑ A ∈ interiorLayer (11:Fin 12) 3, ((6-sixths A:ℕ):ℝ)) = 224 := by
    exact_mod_cast numerical.1
  have eq : 6*escaped model (11:Fin 12) 3 = 150 := by
    rw [escaped,mul_sum,← e]
    apply sum_congr rfl
    intro A _
    unfold model
    ring
  have loss : 6*holes model (11:Fin 12) 3 = 224 := by
    rw [holes,mul_sum,← y]
    apply sum_congr rfl
    intro A _
    rw [Nat.cast_sub (tcap _),Nat.cast_ofNat,insideLoss,model]
    ring
  obtain ⟨dist,gap⟩ := dist_start (i:=(11:Fin 12)) feasible (by decide)
  rw [dist,gap]
  constructor <;> linarith only [eq,loss]

#print axioms Four.LP.Twelve.feasible
#print axioms Four.LP.Twelve.witness
end Twelve

end LP
end Four
