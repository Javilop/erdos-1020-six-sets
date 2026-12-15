import Exactitud

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

/-- Number of k-sets of a linearly ordered m-set which can carry four
    copies under the prefix test, in the worst placement (the first m points). -/
def ballot : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 1
  | m+1, k+1 => if 4*(k+1) ≤ m+1 then ballot m (k+1) + ballot m k else 0

def quiet (A : Edge n) : Prop := ∀ t ≤ n, 4 * occ A t ≤ t

noncomputable def quietLayer (U : Edge n) (k : ℕ) :=
  (U.powersetCard k).filter quiet

lemma in_quiet : A ∈ quietLayer U k ↔ A ⊆ U ∧ A.card = k ∧ quiet A := by
  simp only [quietLayer,mem_filter,mem_powersetCard,and_assoc]

lemma quiet.adjoin (h : quiet A) (s : 4*(A.card+1) ≤ i.val+1) : quiet (insert i A) := by
  intro t ht
  by_cases u : i.val < t
  · have := occ_cap (insert i A) t
    have := card_insert_le i A
    omega
  · have e : cut (insert i A) t = cut A t := by simp [cut,filter_insert,u]
    simpa only [occ,e] using h t ht

lemma quiet.empty : quiet (∅ : Edge n) := by
  intro t _
  simp [occ,cut]

lemma quiet_count (U : Edge n) (k : ℕ) : ballot U.card k ≤ (quietLayer U k).card := by
  suffices ∀ m : ℕ, ∀ U : Edge n, U.card = m → ∀ k, ballot m k ≤ (quietLayer U k).card from
    this U.card U rfl k
  intro m
  induction m with
  | zero =>
    intro V _ k
    by_cases h : k = 0
    · subst k
      exact card_pos.mpr ⟨∅,in_quiet.mpr ⟨empty_subset _,rfl,quiet.empty⟩⟩
    · simp [ballot,h]
  | succ m ih =>
    intro V size k
    cases k with
    | zero => exact card_pos.mpr ⟨∅,in_quiet.mpr ⟨empty_subset _,rfl,quiet.empty⟩⟩
    | succ k =>
      rw [ballot]
      split
      · rename_i h
        have ne : V.Nonempty := card_pos.mp (by omega)
        let z := V.max' ne
        have zv : z ∈ V := max'_mem V ne
        have le : V ⊆ segment n (z.val+1) := by
          intro w hw
          exact segment_mem.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (le_max' _ _ hw)))
        have big := card_le_card le
        rw [segment_count z.isLt] at big
        let W := V.erase z
        have w : W.card = m := by rw [show W = V.erase z from rfl,card_erase_of_mem zv,size];rfl
        let H := quietLayer W (k+1)
        let L := quietLayer W k
        let f := fun A : Edge n => insert z A
        have out {B : Edge n} (b : B ⊆ W) : z ∉ B := fun hz => notMem_erase _ _ (b hz)
        have inj : Set.InjOn f (↑L : Set (Edge n)) := by
          intro a ha b hb eq
          have s := congrArg (fun T => Finset.erase T z) eq
          simpa only [f,erase_insert (out (in_quiet.mp ha).1),
            erase_insert (out (in_quiet.mp hb).1)] using s
        have d : Disjoint H (L.image f) := by
          apply disjoint_left.mpr
          intro A a b
          obtain ⟨B,_,rfl⟩ := mem_image.mp b
          exact out (in_quiet.mp a).1 (mem_insert_self _ _)
        have sub : H ∪ L.image f ⊆ quietLayer V (k+1) := by
          intro A a
          rcases mem_union.mp a with c|c
          · obtain ⟨inc,eq,q⟩ := in_quiet.mp c
            exact in_quiet.mpr ⟨inc.trans (erase_subset _ _),eq,q⟩
          · obtain ⟨B,b,rfl⟩ := mem_image.mp c
            obtain ⟨inc,eq,q⟩ := in_quiet.mp b
            exact in_quiet.mpr ⟨insert_subset zv (inc.trans (erase_subset _ _)),
              (card_insert_of_notMem (out inc)).trans (by omega),q.adjoin (by omega)⟩
        have v := card_le_card sub
        rw [card_union_of_disjoint d,card_image_of_injOn inj] at v
        exact (Nat.add_le_add (ih _ w _) (ih _ w _)).trans v
      · exact Nat.zero_le _

#print axioms Four.LP.quiet_count

end LP

end Four
