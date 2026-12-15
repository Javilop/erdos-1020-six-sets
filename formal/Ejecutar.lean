import Ajustar

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



namespace LP.Blocks

open scoped Classical
variable {x : Edge n → ℝ} {m : ℕ} {U A B C D Z : Edge n} {i j : Fin n}
variable {w h a b c d : List ℕ}

structure Ticket where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  amount : ℕ

namespace Ticket
def fits (w : List ℕ) (T : Balance) (z : Ticket) :=
  accommodates (1::w) (0::T.core.get z.a) (0::T.core.get z.b)
    (0::T.core.get z.c) (1::T.rim.get z.d)

def post (T : Balance) (z : Ticket) : Balance :=
  ⟨((T.core.credit z.a z.amount).credit z.b z.amount).credit z.c z.amount,
    T.rim.credit z.d z.amount⟩
end Ticket

def run (w : List ℕ) : Balance → List Ticket → Balance
  | T,[] => T
  | T,z::v => if z.fits w T then run w (z.post T) v else T

lemma add_ticket (G : PartitionTests x r) (s : 1+w.sum = n) {T : Balance}
    (h : Paid x r w T) {z : Ticket} (ok : z.fits w T = true) : Paid x r w (z.post T) := by
  obtain ⟨l,m,h⟩ := h
  have v := test_avg G (show (1::w).sum ≤ n from s.le) (Book.get_rank l z.a)
    (Book.get_rank l z.b) (Book.get_rank l z.c) (Book.get_rank m z.d) ok
  have u := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) z.amount)
  unfold Paid Ticket.post
  simp only [Book.credit_legal,Book.credit_cost,Book.credit_get]
  exact ⟨l,m,by linarith only [h,u]⟩

lemma run_paid (G : PartitionTests x r) (s : 1+w.sum = n) {T : Balance}
    (h : Paid x r w T) (v : List Ticket) : Paid x r w (run w T v) := by
  induction v generalizing T with
  | nil => exact h
  | cons z v ih =>
    rw [run]
    split
    · rename_i ok
      exact ih (add_ticket G s h ok)
    · exact h

theorem certificate (hr : 0 < r) (size : 4*r = n) (G : PartitionTests x r)
    (hi : i.val+1 = n) {p q : ℕ} (T : Balance) (v : List Ticket)
    (hn : 1+w.sum = n) (first : starts w r T = true)
    (last : ends w n r p q (run w T v) = true) :
    (q:ℝ)*escaped x i r ≤ (p:ℝ)*holes x i r :=
  conclude hr size G hi hn (run_paid G hn (begin_balance x first) v) last

#print axioms Four.LP.Blocks.add_ticket
#print axioms Four.LP.Blocks.run_paid
#print axioms Four.LP.Blocks.certificate

end LP.Blocks

end Four
