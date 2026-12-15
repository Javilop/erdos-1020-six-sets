import Cuadro
import Exteriores
import IgualdadHM

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {F : Family n}

theorem mixed_types (hr : 3 ≤ r) (hn : 4*r+2 ≤ n)
    (late : ¬((r=3 ∧ n≤15) ∨ (r=4 ∧ n≤19) ∨ (r=5 ∧ n≤22)))
    (v : NontrivialValue n r (hmBound n r)) (sh : ShiftedMixed n r) :
    Classification n r := by
  intro F L C
  have large : r+3 ≤ n := by omega
  rw [expected,Models,if_neg (show ¬n ≤ 4*r+1 by omega),if_neg (show ¬n ≤ 4*r+1 by omega),
    if_neg late,if_neg late]
  constructor
  · intro eq
    refine transfer_equality (P:=fun H => Mixed H r) (by omega) large v
      (fun _ σ t => t.restore σ) (Mixed.linked hn) ?_ L C eq.ge
    intro G g o lo
    apply sh G g o
    unfold hmBound at lo
    omega
  · rintro ⟨S,c,E,s,rfl⟩
    have := s.count large
    unfold hmBound
    omega

lemma LargeCover.rename_to (h : LargeCover F) (σ : Equiv.Perm (Fin n)) :
    LargeCover (rename σ F) := by
  intro S sz hit
  apply h (S.map σ.symm.toEmbedding) (by rwa [card_map])
  intro a ha dis
  have d := (disjoint_map σ.toEmbedding).mpr dis
  rw [show (S.map σ.symm.toEmbedding).map σ.toEmbedding = S from rename_back σ.symm S] at d
  exact hit _ ((rename_mem σ).mpr ha) d

/-- Admissibility and exact cardinality are part of the characterization,
    including for models given with arbitrary names for their points. -/
theorem admissible_model (hr : 3 ≤ r) (hn : 4*r ≤ n) (h : Models F r) :
    Legal F r ∧ LargeCover F ∧ F.card = expected n r := by
  unfold Models at h
  unfold expected
  split_ifs at h ⊢ with e f
  · obtain ⟨S,s,rfl⟩ := h
    obtain ⟨σ,eq⟩ := Equiv.Perm.exists_map_finset_eq (segment n (4*r-1)) S
      ((segment_count (by omega)).trans s.symm)
    have z : rename σ (clique n r) = S.powersetCard r := by
      ext a
      obtain ⟨v,rfl⟩ : ∃ v : Edge n, v.map σ.toEmbedding = a :=
        ⟨a.map σ.symm.toEmbedding,rename_back σ.symm a⟩
      rw [rename_mem,clique,mem_powersetCard,mem_powersetCard,← eq,map_subset_map,card_map]
    have ok := clique_ok (n:=n) (r:=r) (by omega) (by omega)
    rw [← z,rename_size]
    exact ⟨ok.1.rename_to σ,LargeCover.rename_to ok.2 σ,clique_size (by omega)⟩
  · obtain ⟨σ,eq⟩ := h.standard (by omega)
    have ok := seven_ok (n:=n) (r:=r) (by omega) (by omega) (by omega)
    have c := ok.1.rename_to σ.symm
    have w := LargeCover.rename_to ok.2 σ.symm
    rw [← eq,rename_cancel] at c w
    refine ⟨c,w,?_⟩
    rw [← rename_size σ,eq]
    cases r with
    | zero => omega
    | succ k => exact seven_count (by omega)
  · obtain ⟨S,c,E,s,rfl⟩ := h
    have := s.count (by omega)
    exact ⟨s.legal,s.cover (by omega),by unfold hmBound;omega⟩

#print axioms mixed_types
#print axioms admissible_model

end Four
