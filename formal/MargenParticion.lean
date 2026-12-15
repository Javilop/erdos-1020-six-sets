import Giro

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

noncomputable def escaped (x : Edge n → ℝ) (i : Fin n) (r : ℕ) :=
  ∑ Z ∈ throughLayer i r, x Z

noncomputable def holes (x : Edge n → ℝ) (i : Fin n) (r : ℕ) :=
  ∑ A ∈ interiorLayer i r, insideLoss x A

/-- Two incidence counts with the same degrees. The first charges the
    forced zeros. The second permits a bad member to pay for a whole
    partition. Neither requires that x is monotone. -/
theorem partition_rate (hr : 3 ≤ r) (hn : 4*r = n) (hi : i.val+1 = n) (G : PartitionTests x r) :
    (ballot (3*r-2) (r-2):ℝ) * ((partners r:ℝ) - (badMax r:ℝ)) * escaped x i r ≤
      (partners r:ℝ)^2 * (holes x i r - escaped x i r) := by
  have a := sum_le_sum (s:=throughLayer i r)
    (fun Z z => saved (by omega : 0 < r) hn G (mem_rim.mp z).1)
  have b := sum_le_sum (s:=throughLayer i r)
    (fun Z z => limited hr hn G (mem_rim.mp z).1)
  rw [sum_add_distrib,← mul_sum,flat_links i (by omega) hn (insideLoss x)] at a
  rw [← mul_sum,flat_links i (by omega) hn (regularLoss x)] at b
  have paid := fixed_cost hr hn hi G
  let d : ℝ := partners r
  let m : ℝ := ballot (3*r-2) (r-2)
  let g := ∑ A ∈ interiorLayer i r, regularLoss x A
  have step : m*g ≤ d*(holes x i r - escaped x i r) := by
    rw [mul_sub]
    apply le_sub_iff_add_le'.mpr
    exact (add_le_add le_rfl paid).trans a
  have right : (d-(badMax r : ℝ))*escaped x i r ≤ d*g := b
  calc
    _ = m * ((d-(badMax r : ℝ))*escaped x i r) := mul_assoc _ _ _
    _ ≤ m * (d*g) := mul_le_mul_of_nonneg_left right (Nat.cast_nonneg _)
    _ = d * (m*g) := mul_left_comm _ _ _
    _ ≤ d * (d * (holes x i r - escaped x i r)) :=
      mul_le_mul_of_nonneg_left step (Nat.cast_nonneg _)
    _ = _ := by rw [sq,mul_assoc]

lemma partition_constants (hr : 3 ≤ r) (hu : r ≤ 6) :
    0 < ballot (3*r-2) (r-2) ∧ badMax r < partners r ∧
    2 * (partners r)^2 ≤ 90 * (ballot (3*r-2) (r-2) * (partners r - badMax r)) := by
  interval_cases r <;> decide +kernel

theorem charged (hr : 3 ≤ r) (hu : r ≤ 6) (hn : 4*r = n)
    (hi : i.val+1 = n) (G : PartitionTests x r) :
    2 * escaped x i r ≤ 90 * (holes x i r - escaped x i r) := by
  obtain ⟨mb,bd,le⟩ := partition_constants hr hu
  have bound := partition_rate hr hn hi G
  let t : ℝ := (ballot (3*r-2) (r-2):ℝ) * ((partners r:ℝ) - (badMax r:ℝ))
  have pos : 0 < t := mul_pos (by exact_mod_cast mb)
    (sub_pos.mpr (by exact_mod_cast bd))
  have dm : 0 < (partners r:ℝ) := by exact_mod_cast (show 0 < partners r by omega)
  have cn : 2 * (partners r:ℝ)^2 ≤ 90 * t := by
    unfold t
    rw [← Nat.cast_sub bd.le]
    exact_mod_cast le
  have ep : 0 ≤ escaped x i r :=
    sum_nonneg fun Z z => (G.range _ (mem_rim.mp z).1).1
  have q : 0 ≤ holes x i r - escaped x i r :=
    nonneg_of_mul_nonneg_right ((mul_nonneg pos.le ep).trans bound) (pow_pos dm _)
  apply le_of_mul_le_mul_left _ pos
  change t * escaped x i r ≤ _ at bound
  linarith only [bound,mul_le_mul_of_nonneg_right cn q]

#print axioms Four.LP.partition_rate
#print axioms Four.LP.partition_constants
#print axioms Four.LP.charged

end LP

end Four
