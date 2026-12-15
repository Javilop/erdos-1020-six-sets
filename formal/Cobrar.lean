import Cuaderno

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



namespace LP.Blocks

open scoped Classical
variable {x : Edge n → ℝ} {m : ℕ} {U A B C D Z : Edge n} {i j : Fin n}
variable {w h a b c d : List ℕ}

namespace Book
variable {S L R : Book}

lemma sift (s : (fork L R).sorted = true) :
    L.sorted = true ∧ R.sorted = true ∧ L.hi < R.lo := by
  simpa only [sorted,Bool.and_eq_true,Nat.blt_eq,and_assoc] using s

lemma order (s : S.sorted = true) : S.lo ≤ S.hi := by
  induction S with
  | line => exact le_rfl
  | fork L R u v =>
    obtain ⟨l,r,h⟩ := sift s
    exact (u l).trans (h.le.trans (v r))

lemma enclosed (s : S.sorted = true) (t : A ∈ S.bag n w k) :
    ∃ a : List ℕ, A ∈ tiles n (1::w) (k::a) ∧ S.lo ≤ index a ∧ index a ≤ S.hi := by
  induction S with
  | line a u => exact ⟨a,t,le_rfl,le_rfl⟩
  | fork L R u v =>
    obtain ⟨l,r,h⟩ := sift s
    rcases mem_union.mp t with p|p
    · obtain ⟨a,q,f,g⟩ := u l p
      exact ⟨a,q,f,g.trans (h.le.trans (order r))⟩
    · obtain ⟨a,q,f,g⟩ := v r p
      exact ⟨a,q,(order l).trans (h.le.trans f),g⟩

lemma bags_disjoint (n : ℕ) (w : List ℕ) (k : ℕ) (s : (fork L R).sorted = true) :
    Disjoint (L.bag n w k) (R.bag n w k) := by
  obtain ⟨l,r,h⟩ := sift s
  apply disjoint_left.mpr
  intro A a b
  obtain ⟨p,q,_,f⟩ := enclosed l a
  obtain ⟨p',q',g,_⟩ := enclosed r b
  have t := List.cons.inj (tile_unique q q')
  rw [t.2] at f
  omega

lemma line_legal {u : ℕ} (g : (line a u).legal w r k = true) :
    valid (1::w) (k::a) = true ∧ (k::a).sum = r := by
  simpa only [legal,Bool.and_eq_true,Nat.beq_eq,List.sum_cons] using g

lemma bag_count (s : S.sorted = true) (g : S.legal w r k = true) (hn : 1+w.sum = n) :
    (S.bag n w k).card = S.count w k := by
  induction S with
  | line => exact (tile_count (show (1::w).sum ≤ n from hn.le) (line_legal g).1).1
  | fork L R u v =>
    simp only [legal,Bool.and_eq_true] at g
    rw [bag,count,card_union_of_disjoint (bags_disjoint _ _ _ s),
      u (sift s).1 g.1,v (sift s).2.1 g.2]

lemma uniform (g : S.legal w r k = true) (p : A ∈ S.bag n w k) : A.card = r := by
  induction S with
  | line => exact (tile_bounds p).2.trans (line_legal g).2
  | fork L R u v =>
    simp only [legal,Bool.and_eq_true] at g
    exact (mem_union.mp p).elim (u g.1) (v g.2)

lemma fills_core (s : S.sorted = true) (g : S.legal w r 0 = true)
    (hi : i.val+1 = n) (hn : 1+w.sum = n) (cnt : S.count w 0 = (n-1).choose r) :
    S.bag n w 0 = interiorLayer i r := by
  apply eq_of_subset_of_card_le
  · intro A a
    obtain ⟨b,t,_,_⟩ := enclosed s a
    exact mem_core.mpr ⟨uniform g a,zero_side hi hn t⟩
  · rw [bag_count s g hn,cnt]
    simp [interiorLayer]

lemma fills_rim (hr : 0 < r) (size : 4*r = n)
    (s : S.sorted = true) (g : S.legal w r 1 = true)
    (hi : i.val+1 = n) (hn : 1+w.sum = n) (cnt : S.count w 1 = (n-1).choose (r-1)) :
    S.bag n w 1 = throughLayer i r := by
  apply eq_of_subset_of_card_le
  · intro A a
    obtain ⟨b,t,_,_⟩ := enclosed s a
    exact mem_rim.mpr ⟨uniform g a,one_side hi hn t⟩
  · rw [bag_count s g hn,cnt,degrees_layer hr size]

end Book

#print axioms Four.LP.Blocks.Book.fills_core
#print axioms Four.LP.Blocks.Book.fills_rim

end LP.Blocks
end Four
