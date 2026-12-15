import Cobrar

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



namespace LP.Blocks

open scoped Classical
variable {x : Edge n → ℝ} {m : ℕ} {U A B C D Z : Edge n} {i j : Fin n}
variable {w h a b c d : List ℕ}

namespace Book
variable {S : Book} {p q : ℕ}

lemma collect_left (G : PartitionTests x r) (s : S.sorted = true) (g : S.legal w r 0 = true)
    (u : S.accepts w p = true) (hn : 1+w.sum = n) :
    S.cost w 0 (insideLoss x) ≤ (p:ℝ) * ∑ A ∈ S.bag n w 0, insideLoss x A := by
  induction S with
  | line a v =>
    obtain ⟨ok,uniform⟩ := line_legal g
    obtain ⟨e,pos⟩ := tile_count (show (1::w).sum ≤ n from hn.le) ok
    have le : (v:ℝ) ≤ (p:ℝ) * (tiles n (1::w) (0::a)).card := by
      simp only [accepts,decide_eq_true_eq] at u
      rw [e]
      exact_mod_cast u
    have h : 0 ≤ avg (tiles n (1::w) (0::a)) (insideLoss x) :=
      avg_pos _ fun A ha => sub_nonneg.mpr (G.range _ ((tile_bounds ha).2.trans uniform)).2
    rw [bag,cost,← avg_eq _ _ (by rw [e];exact pos),← mul_assoc]
    exact mul_le_mul_of_nonneg_right le h
  | fork L R l h =>
    simp only [legal,accepts,Bool.and_eq_true] at g u
    rw [bag,cost,sum_union (bags_disjoint _ _ _ s),mul_add]
    exact add_le_add (l (sift s).1 g.1 u.1) (h (sift s).2.1 g.2 u.2)

lemma collect_right (G : PartitionTests x r) (s : S.sorted = true) (g : S.legal w r 1 = true)
    (u : S.covers w q = true) (hn : 1+w.sum = n) :
    (q:ℝ) * (∑ A ∈ S.bag n w 1, x A) ≤ S.cost w 1 x := by
  induction S with
  | line a v =>
    obtain ⟨ok,uniform⟩ := line_legal g
    obtain ⟨e,pos⟩ := tile_count (show (1::w).sum ≤ n from hn.le) ok
    have h : 0 ≤ avg (tiles n (1::w) (1::a)) x :=
      avg_pos _ fun A ha => (G.range _ ((tile_bounds ha).2.trans uniform)).1
    rw [bag,cost,← avg_eq _ _ (by rw [e];exact pos),← mul_assoc]
    simp only [covers,Bool.or_eq_true,decide_eq_true_eq] at u
    rcases u with eq|safe
    · exact mul_le_mul_of_nonneg_right (by rw [e];exact_mod_cast eq) h
    · have z := avg_zero (tiles n (1::w) (1::a)) (f:=x) (fun A ha =>
        G.zero _ ((tile_bounds ha).2.trans uniform) (tile_forced ha safe))
      rw [z,mul_zero,mul_zero]
  | fork L R l h =>
    simp only [legal,covers,Bool.and_eq_true] at g u
    rw [bag,cost,sum_union (bags_disjoint _ _ _ s),mul_add]
    exact add_le_add (l (sift s).1 g.1 u.1) (h (sift s).2.1 g.2 u.2)

end Book

structure Balance where
  core : Book
  rim : Book

def Paid (x : Edge n → ℝ) (r : ℕ) (w : List ℕ) (S : Balance) : Prop :=
  S.core.legal w r 0 = true ∧ S.rim.legal w r 1 = true ∧
  S.rim.cost w 1 x ≤ S.core.cost w 0 (insideLoss x)

def starts (w : List ℕ) (r : ℕ) (S : Balance) :=
  S.core.legal w r 0 && S.rim.legal w r 1 && S.core.empty && S.rim.empty

def ends (w : List ℕ) (n r p q : ℕ) (S : Balance) :=
  S.core.sorted && S.rim.sorted && S.core.accepts w p && S.rim.covers w q &&
  Nat.beq (S.core.count w 0) ((n-1).choose r) &&
  Nat.beq (S.rim.count w 1) ((n-1).choose (r-1))

variable {T : Balance} {p q : ℕ}

lemma begin_balance (x : Edge n → ℝ) (u : starts w r T = true) : Paid x r w T := by
  simp only [starts,Bool.and_eq_true] at u
  refine ⟨u.1.1.1,u.1.1.2,?_⟩
  rw [Book.cost_zero u.2,Book.cost_zero u.1.2]

lemma conclude (hr : 0 < r) (size : 4*r = n) (G : PartitionTests x r)
    (hi : i.val+1 = n) (hn : 1+w.sum = n) (v : Paid x r w T)
    (h : ends w n r p q T = true) :
    (q:ℝ)*escaped x i r ≤ (p:ℝ)*holes x i r := by
  simp only [ends,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨l,m⟩,a⟩,b⟩,c⟩,d⟩ := h
  obtain ⟨u,t,paid⟩ := v
  have low := Book.collect_right G m t b hn
  have high := Book.collect_left G l u a hn
  rw [Book.fills_core l u hi hn c] at high
  rw [Book.fills_rim hr size m t hi hn d] at low
  exact low.trans (paid.trans high)

#print axioms Four.LP.Blocks.Book.collect_left
#print axioms Four.LP.Blocks.Book.collect_right
#print axioms Four.LP.Blocks.conclude

end LP.Blocks

end Four
