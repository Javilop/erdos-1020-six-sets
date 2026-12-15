import CuatroFranjas

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



namespace LP.Blocks

open scoped Classical
variable {x : Edge n → ℝ} {m : ℕ} {U A B C D Z : Edge n} {i j : Fin n}
variable {w h a b c d : List ℕ}

def index : List ℕ → ℕ
  | [] => 0
  | k::u => k + 16 * index u

inductive Book where
  | line (a : List ℕ) (u : ℕ)
  | fork (left right : Book)

namespace Book

def get : Book → ℕ → List ℕ
  | .line a _,_ => a
  | .fork L R,i => if Nat.beq (i%2) 0 then L.get (i/2) else R.get (i/2)

def credit : Book → ℕ → ℕ → Book
  | .line a u,_,p => .line a (u+p)
  | .fork L R,i,p => if Nat.beq (i%2) 0 then .fork (L.credit (i/2) p) R
      else .fork L (R.credit (i/2) p)

def lo : Book → ℕ
  | .line a _ => index a
  | .fork L _ => L.lo

def hi : Book → ℕ
  | .line a _ => index a
  | .fork _ R => R.hi

def sorted : Book → Bool
  | .line _ _ => true
  | .fork L R => L.sorted && R.sorted && Nat.blt L.hi R.lo

def empty : Book → Bool
  | .line _ u => Nat.beq u 0
  | .fork L R => L.empty && R.empty

def legal (w : List ℕ) (r k : ℕ) : Book → Bool
  | .line a _ => valid (1::w) (k::a) && Nat.beq (k+a.sum) r
  | .fork L R => L.legal w r k && R.legal w r k

def count (w : List ℕ) (k : ℕ) : Book → ℕ
  | .line a _ => coeff (1::w) (k::a)
  | .fork L R => L.count w k + R.count w k

def accepts (w : List ℕ) (p : ℕ) : Book → Bool
  | .line a u => decide (u ≤ p * coeff (1::w) (0::a))
  | .fork L R => L.accepts w p && R.accepts w p

def covers (w : List ℕ) (p : ℕ) : Book → Bool
  | .line a u => decide (p * coeff (1::w) (1::a) ≤ u) || forced (1::w) (1::a)
  | .fork L R => L.covers w p && R.covers w p

def bag (n : ℕ) (w : List ℕ) (k : ℕ) : Book → Family n
  | .line a _ => tiles n (1::w) (k::a)
  | .fork L R => L.bag n w k ∪ R.bag n w k

noncomputable def cost (w : List ℕ) (k : ℕ) (x : Edge n → ℝ) : Book → ℝ
  | .line a u => (u:ℝ) * avg (tiles n (1::w) (k::a)) x
  | .fork L R => L.cost w k x + R.cost w k x

variable {S : Book} {p q : ℕ}

lemma get_rank (g : S.legal w r k = true) (p : ℕ) :
    (k::S.get p).sum = r := by
  induction S generalizing p with
  | line a u =>
    simp only [legal,Bool.and_eq_true,Nat.beq_eq] at g
    exact g.2
  | fork L R u v =>
    simp only [legal,Bool.and_eq_true] at g
    rw [get]
    split
    · exact u g.1 _
    · exact v g.2 _

@[simp] lemma credit_get (S : Book) (i p q : ℕ) : (S.credit i p).get q = S.get q := by
  induction S generalizing i q with
  | line => rfl
  | fork L R u v =>
    rw [credit]
    split <;> simp only [get,u,v]

@[simp] lemma credit_legal (S : Book) (w : List ℕ) (r k i p : ℕ) :
    (S.credit i p).legal w r k = S.legal w r k := by
  induction S generalizing i with
  | line => rfl
  | fork L R u v =>
    rw [credit]
    split <;> simp only [legal,u,v]

lemma cost_zero (e : S.empty = true) (x : Edge n → ℝ) (w : List ℕ) (k : ℕ) :
    S.cost w k x = 0 := by
  induction S with
  | line a u =>
    simp [empty,Nat.beq_eq] at e
    simp [cost,e]
  | fork L R u v =>
    simp only [empty,Bool.and_eq_true] at e
    rw [cost,u e.1,v e.2,add_zero]

lemma credit_cost (S : Book) (w : List ℕ) (k : ℕ) (x : Edge n → ℝ) (i p : ℕ) :
    (S.credit i p).cost w k x = S.cost w k x +
      (p:ℝ) * avg (tiles n (1::w) (k::S.get i)) x := by
  induction S generalizing i with
  | line => simp only [credit,cost,get,Nat.cast_add,add_mul]
  | fork L R u v =>
    rw [credit,get]
    split <;> simp only [cost,u,v] <;> ring

end Book

#print axioms Four.LP.Blocks.Book.get_rank
#print axioms Four.LP.Blocks.Book.credit_cost

end LP.Blocks

end Four
