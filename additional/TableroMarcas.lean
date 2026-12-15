import MarcasCuatro

open Finset Erdos1020Proof
namespace Four.Next.Chart
variable {n t j : ℕ} {S K : Edge n} {F : Family n}
variable (d : Chart K t)
set_option maxHeartbeats 1500000
set_option Elab.async false

def toll (F : Family n) (b : ℕ → Fin 3 → Edge t) (P : Edge n) (i : Fin 3) : ℕ :=
  bit (d.holes F P (5-P.card) i) (b P.card i)

theorem charge (s : S.card = 4) (inc : S ⊆ K)
    (bl : ∀ R ∈ S.powersetCard 2, Blocks F (K \ R))
    (b : ℕ → Fin 3 → Edge t) (size : ∀ j i, (b j i).card = 5-j)
    (sep : ∀ j l i u, i ≠ u → Disjoint (b j i) (b l u)) :
    Protected S (d.toll F b) := by
  intro R rs small p le dis
  obtain ⟨V,rv,vs,sz⟩ := exists_subsuperset_card_eq rs small (by omega)
  let a (i) := d.petal i (b (p i).card i)
  have cut (i) : p i ⊆ K := (le i).trans (rs.trans inc)
  have away (i) : Disjoint (K \ V) (p i ∪ a i) := by
    refine disjoint_union_right.mpr ⟨?_,Disjoint.mono_left sdiff_subset (d.dk _ _)⟩
    exact disjoint_left.mpr fun _ u h => (mem_sdiff.mp u).2 (rv (le _ h))
  have ds (i u) (ne : i ≠ u) : Disjoint (p i ∪ a i) (p u ∪ a u) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨dis i u ne,Disjoint.mono_left (cut i) (d.dk _ _)⟩,
       disjoint_union_right.mpr ⟨(Disjoint.mono_left (cut u) (d.dk _ _)).symm,
         d.petals ne (sep _ _ i u ne)⟩⟩
  obtain ⟨i,h⟩ := not_forall.mp (bl V (mem_powersetCard.mpr ⟨vs,sz⟩)
    (fun i => p i ∪ a i) away ds)
  exact ⟨i,le_of_eq (if_pos (d.hmem.mpr ⟨size _ _,h⟩)).symm⟩

def tier (F : Family n) (S : Edge n) (j : ℕ) :=
  (S.powersetCard j).biUnion fun P => d.group F P (5-j)

theorem tcard (inc : S ⊆ K) (j : ℕ) :
    (d.tier F S j).card =
      ∑ P ∈ S.powersetCard j, ∑ i, (d.holes F P (5-j) i).card := by
  unfold tier
  rw [card_biUnion]
  · apply sum_congr rfl
    intro P hP
    exact d.gcard ((mem_powersetCard.mp hP).1.trans inc) F (5-j)
  · intro P hP Q hQ ne
    exact d.gsep ((mem_powersetCard.mp hP).1.trans inc)
      ((mem_powersetCard.mp hQ).1.trans inc) ne _ _ _

theorem tsep (inc : S ⊆ K) {l : ℕ} (diff : j ≠ l) :
    Disjoint (d.tier F S j) (d.tier F S l) := by
  apply disjoint_left.mpr
  intro A h g
  obtain ⟨P,hP,a⟩ := mem_biUnion.mp h
  obtain ⟨Q,hQ,b⟩ := mem_biUnion.mp g
  obtain ⟨ps,pc⟩ := mem_powersetCard.mp hP
  obtain ⟨qs,qc⟩ := mem_powersetCard.mp hQ
  have ne : P ≠ Q := fun e => diff (pc.symm.trans ((congrArg card e).trans qc))
  exact disjoint_left.mp (d.gsep (ps.trans inc) (qs.trans inc) ne _ _ _) a b

theorem tsub (inc : S ⊆ K) (small : j ≤ 5) :
    d.tier F S j ⊆ meetFamily (segment n 3) 6 \ F := by
  intro A h
  obtain ⟨P,hP,a⟩ := mem_biUnion.mp h
  obtain ⟨ps,pc⟩ := mem_powersetCard.mp hP
  exact d.gsub (ps.trans inc) F (by omega) a

theorem tall (inc : S ⊆ K) :
    (d.tier F S 0).card + (d.tier F S 1).card + (d.tier F S 2).card ≤
    (meetFamily (segment n 3) 6 \ F).card := by
  rw [← card_union_of_disjoint (d.tsep inc (by decide : 0 ≠ 1)),
      ← card_union_of_disjoint (disjoint_union_left.mpr
        ⟨d.tsep inc (by decide : 0 ≠ 2),d.tsep inc (by decide : 1 ≠ 2)⟩)]
  exact card_le_card (union_subset (union_subset (d.tsub inc (by decide)) (d.tsub inc (by decide)))
    (d.tsub inc (by decide)))

#print axioms charge
#print axioms tall
end Four.Next.Chart
