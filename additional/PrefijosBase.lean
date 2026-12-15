import Frontera

open Finset Erdos1020Proof
namespace Four.Next.Window
variable {n : ℕ} {S : Edge n} {w : Edge n → Fin 3 → ℕ}
set_option maxHeartbeats 2400000
set_option Elab.async false

/-- Zero-based places in the three rows [0,3,4,6], [1,4,5,6], [2,5,3,6].
    Unused entries are assigned place four. -/
def place (i : Fin 3) (x : Fin 7) : ℕ :=
  if x.val = i.val then 0 else if x.val = i.val+3 then 1
  else if x.val = (i.val+1)%3+3 then 2 else if x.val = 6 then 3 else 4

def initial (i : Fin 3) (j : ℕ) : Edge 7 :=
  univ.filter (fun x => place i x < j)

theorem initial_size (i : Fin 3) (j : ℕ) (hj : j ≤ 4) :
    (initial i j).card = j := by
  have h : ∀ i : Fin 3, ∀ b : Fin 5, (initial i b.val).card = b.val := by decide +kernel
  exact h i ⟨j,by omega⟩

theorem initial_sep {i u : Fin 3} (ne : i ≠ u) {j l : ℕ} (hj : j+l ≤ 4) :
    Disjoint (initial i j) (initial u l) := by
  have check : ∀ i u : Fin 3, i ≠ u → ∀ x : Fin 7, 3 ≤ place i x + place u x :=
    by decide +kernel
  apply disjoint_left.mpr
  intro x hv hw
  have h := check i u ne x
  have a : place i x < j := (mem_filter.mp hv).2
  have b : place u x < l := (mem_filter.mp hw).2
  omega

def Guard (S : Edge n) (w : Edge n → Fin 3 → ℕ) : Prop :=
  ∀ R ⊆ S, R.card ≤ 4 → ∀ p : Fin 3 → Edge n,
    (∀ i, p i ⊆ R) → (∀ i u, i ≠ u → Disjoint (p i) (p u)) →
      ∃ i, 1 ≤ w (p i) i

/-- Shorter prefixes are all missing, and the total first-present length
    is at least five. Length five means that all five options are absent. -/
theorem first_lengths (safe : Guard S w) (e : Fin 7 ↪ Fin n)
    (toS : ∀ x, e x ∈ S) :
    ∃ a : Fin 3 → ℕ, (∀ i, a i ≤ 5) ∧ 5 ≤ ∑ i, a i ∧
      ∀ i j, j < a i → 1 ≤ w ((initial i j).map e) i := by
  let p (i : Fin 3) (j : ℕ) := j = 5 ∨ (j ≤ 4 ∧ w ((initial i j).map e) i = 0)
  have ex (i) : ∃ j, p i j := ⟨5,Or.inl rfl⟩
  let a (i) := Nat.find (ex i)
  have up (i) : a i ≤ 5 := Nat.find_min' (ex i) (Or.inl rfl)
  refine ⟨a,up,?_,?_⟩
  · by_contra ht
    let P (i) := (initial i (a i)).map e
    let R := univ.biUnion P
    have le (i) : a i ≤ 4 := by
      have := single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    have small : R.card ≤ 4 := by
      refine card_biUnion_le.trans ?_
      have eq : ∑ i, (P i).card = ∑ i, a i :=
        sum_congr rfl fun i _ => (card_map _).trans (initial_size i _ (le i))
      omega
    have rs : R ⊆ S := by
      intro x hx
      obtain ⟨i,_,u⟩ := mem_biUnion.mp hx
      obtain ⟨z,_,rfl⟩ := mem_map.mp u
      exact toS z
    have dis (i u) (ne : i ≠ u) : Disjoint (P i) (P u) := by
      have q : ∑ b ∈ ({i,u} : Finset (Fin 3)), a b ≤ ∑ b, a b :=
        sum_le_sum_of_subset (subset_univ _)
      rw [sum_insert (by simpa using ne : i ∉ ({u} : Finset (Fin 3))),sum_singleton] at q
      exact (disjoint_map e).mpr (initial_sep ne (by omega))
    obtain ⟨i,hit⟩ := safe R rs small P (fun i _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩) dis
    have sp : p i (a i) := Nat.find_spec (ex i)
    rcases sp with eq|⟨_,eq⟩
    · have := le i
      omega
    · change 1 ≤ w ((initial i (a i)).map e) i at hit
      omega
  · intro i j h
    have lt : j ≤ 4 := by have := up i; omega
    have notp : ¬ p i j := Nat.find_min (ex i) h
    exact Nat.one_le_iff_ne_zero.mpr (fun z => notp (Or.inr ⟨lt,z⟩))

def weight (t j : ℕ) := Nat.choose 7 j * t.choose (5-j)

def amount (t a : ℕ) := ∑ j ∈ range 5, if j < a then weight t j else 0

def need (t : ℕ) := if t = 15 then 26313 else 33628

theorem price {t : ℕ} (ht : t = 15 ∨ t = 16) (a : Fin 3 → ℕ)
    (cap : ∀ i, a i ≤ 5) (lo : 5 ≤ ∑ i, a i) :
    need t ≤ ∑ i, amount t (a i) := by
  rw [Fin.sum_univ_three] at lo ⊢
  have small : ∀ i j k : Fin 6, 5 ≤ i.val+j.val+k.val →
      need t ≤ amount t i.val + amount t j.val + amount t k.val := by
    rcases ht with rfl|rfl <;> decide +kernel
  exact small ⟨_,Nat.lt_succ_of_le (cap 0)⟩ ⟨_,Nat.lt_succ_of_le (cap 1)⟩
    ⟨_,Nat.lt_succ_of_le (cap 2)⟩ lo

theorem fixed {t : ℕ} (ht : t = 15 ∨ t = 16) (safe : Guard S w)
    (e : Fin 7 ↪ Fin n) (toS : ∀ x, e x ∈ S) :
    need t ≤ ∑ j ∈ range 5, weight t j * ∑ i, w ((initial i j).map e) i := by
  obtain ⟨a,cap,lo,miss⟩ := first_lengths safe e toS
  refine (price ht a cap lo).trans ?_
  unfold amount
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  split
  · next h => exact Nat.le_mul_of_pos_right _ (miss i j h)
  · exact Nat.zero_le _

#print axioms first_lengths
#print axioms price
#print axioms fixed
end Four.Next.Window
