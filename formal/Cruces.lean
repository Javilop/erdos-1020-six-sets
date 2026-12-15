import Frecuencia

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

lemma degrees_layer (hr : 0 < r) (hn : 4*r = n) (i : Fin n) :
    (throughLayer i r).card = (n-1).choose (r-1) := by
  have t := split_layer i r (fun _ => 1)
  have f : (layer n r).card = n.choose r := by simp [layer]
  have g : (interiorLayer i r).card = (n-1).choose r := by simp [interiorLayer]
  obtain ⟨u,v⟩ := boundary_degrees hr hn
  simp only [sum_const,nsmul_eq_mul,mul_one,f,g,u,v,Nat.cast_mul,Nat.cast_ofNat] at t
  exact_mod_cast (show ((throughLayer i r).card:ℝ) = ((n-1).choose (r-1):ℝ) by linarith only [t])

lemma average_overlap (hr : 0 < r) (hn : 4*r = n) (a : A.card = r) :
    4 * (∑ Z ∈ layer n r, ((A ∩ Z).card:ℝ)) = (n.choose r:ℝ)*r := by
  have e (Z : Edge n) : ((A ∩ Z).card:ℝ) = ∑ i ∈ A, if i ∈ Z then (1:ℝ) else 0 := by
    have d : A.filter (· ∈ Z) = A ∩ Z := by ext i; simp
    rw [← sum_filter,d,sum_const,nsmul_eq_mul,mul_one]
  have f (i : Fin n) : (∑ Z ∈ layer n r, if i ∈ Z then (1:ℝ) else 0) =
      ((n-1).choose (r-1):ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast degrees_layer hr hn i
  simp only [e]
  rw [sum_comm]
  simp only [f,sum_const,nsmul_eq_mul,a,(boundary_degrees hr hn).1,Nat.cast_mul,Nat.cast_ofNat]
  ring

#print axioms Four.LP.average_overlap

end LP

end Four
