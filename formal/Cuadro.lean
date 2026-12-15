import Borde
import SieteGrafo
import Valor

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



variable {F : Family n} {cap ℓ b : ℕ}

def CompleteType (F : Family n) (r : ℕ) :=
  ∃ S : Edge n, S.card = 4*r-1 ∧ F = S.powersetCard r

/-- All models in the nontrivial problem, in order of the columns
    of the table. The admissibility conditions live in Seeds. -/
def Models (F : Family n) (r : ℕ) :=
  if n ≤ 4*r+1 then CompleteType F r else
  if (r=3 ∧ n≤15) ∨ (r=4 ∧ n≤19) ∨ (r=5 ∧ n≤22) then TwoOfSeven F r else Mixed F r

def Classification (n r : ℕ) :=
  ∀ F : Family n, Legal F r → LargeCover F → (F.card = expected n r ↔ Models F r)

lemma CompleteType.count (h : CompleteType F r) : F.card = (4*r-1).choose r := by
  obtain ⟨S,sz,rfl⟩ := h
  rw [card_powersetCard,sz]

theorem border_types (hr : 0 < r) (hn : 4*r = n) : Classification n r := by
  intro F L _
  rw [expected,Models,if_pos (show n ≤ 4*r+1 by omega),if_pos (by omega)]
  constructor
  · intro eq
    unfold CompleteType
    rw [hn] at eq ⊢
    exact boundary_clique hr hn L eq
  · exact CompleteType.count

theorem after_border_types (hn : 4*r+1 = n) (t : Tight r ℓ)
    (floor : (4*r-1).choose r ≤ cap+1+ℓ) (h : Within n r cap)
    (strict : cap < (4*r-1).choose r) : Classification n r := by
  intro F L C
  have hr := t.pos
  rw [expected,Models,if_pos (show n ≤ 4*r+1 by omega),if_pos (by omega)]
  constructor
  · intro e
    obtain ⟨S,s,sub⟩ := near_clique t (by omega) (by omega) floor h F L C (by omega)
    exact ⟨S,s,eq_of_subset_of_card_le
      (fun a ha => mem_powersetCard.mpr ⟨sub _ ha,L.unif a ha⟩)
      (by rw [card_powersetCard,s,e])⟩
  · exact CompleteType.count

theorem seven_types (hr : 2 ≤ r) (hn : 4*r+1 < n) (large : 3*r+5 ≤ n)
    (early : (r=3 ∧ n≤15) ∨ (r=4 ∧ n≤19) ∨ (r=5 ∧ n≤22))
    (sz : sevenSize n r = b)
    (v : NontrivialValue n r b ∧
      ∀ G : Family n, Game G r → (outs G).Nonempty → G.card = b → G = seven n r) :
    Classification n r := by
  have s : (seven n r).card = b := by
    cases r with
    | zero => omega
    | succ k => exact (seven_count (by omega)).trans sz
  intro F L C
  rw [expected,Models,if_neg (not_le.mpr hn),if_neg (not_le.mpr hn),
    if_pos early,if_pos early,sz]
  exact classify_seven hr (by omega) large v.1 s v.2 L C

#print axioms after_border_types
#print axioms seven_types

end Four
