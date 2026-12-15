import Recuento
import CuatroResultados

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {F : Family n}

/-- Equality written with the cardinality of symmetric difference and a
    witness to the minimum. No division in the natural numbers. -/
def EqualityAt (F : Family n) (r : ℕ) := ∃ C : Edge n, C.card = 3 ∧
  (∀ T : Edge n, T.card = 3 → distance F (meetFamily C r) ≤ distance F (meetFamily T r)) ∧
  den r * distance F (meetFamily C r) = num r * (star n r - F.card)

lemma positive_equality (hr : 3 ≤ r) (hr' : r ≤ 6) (hn : 4*r+1 ≤ n)
    (b : BestDistance r) (L : Legal F r) (pos : F.card < star n r) :
    EqualityAt F r ↔ Saturates F r (num r) (den r) := by
  obtain ⟨d,_,_,U,_⟩ := b
  have sm := Nat.mul_le_mul_left (num r) pos.le
  constructor
  · rintro ⟨C,c,h,eq⟩
    rw [Nat.mul_sub_left_distrib] at eq
    refine ⟨pos,fun T t => ?_⟩
    have := Nat.mul_le_mul_left (den r) (h T t)
    omega
  · intro s
    obtain ⟨C,c,v⟩ := deficit_form hr hr' hn (U n hn) F L
    rw [Nat.mul_sub_left_distrib] at v
    have w := s.2 C c
    refine ⟨C,c,?_,by rw [Nat.mul_sub_left_distrib];omega⟩
    intro T t
    have w' := s.2 T t
    exact Nat.le_of_mul_le_mul_left (by omega) d

/-- All equality cases. At deficit zero, the ordinary extremizers
    have distance zero. At positive deficit only the clique is possible. -/
theorem eq_classification (hr : 3 ≤ r) (hr' : r ≤ 6) (hn : 4*r+1 ≤ n)
    (b : BestDistance r) (u : UniqueSharp r) (L : Legal F r) :
    EqualityAt F r ↔ (∃ C : Edge n, C.card = 3 ∧ F = meetFamily C r) ∨
      (n = 4*r+1 ∧ CompleteType F r) := by
  rw [← ordinary_equality hr hr' hn _ L]
  have v := level_all hr hr' hn _ L.unif L.free
  rcases v.eq_or_lt with q | q
  · simp only [q,true_or,iff_true]
    obtain ⟨C,c,e⟩ := (ordinary_equality hr hr' hn _ L).mp q
    refine ⟨C,c,?_,?_⟩
    · intro T _
      rw [e]
      simp [distance]
    · rw [q,e]
      simp [distance]
  · rw [positive_equality hr hr' hn b L q,u n hn F L,or_iff_right q.ne]

#print axioms eq_classification

end Four
