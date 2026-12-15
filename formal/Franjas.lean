import CasiCompleta

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



namespace LP.Blocks

open scoped Classical
variable {x : Edge n → ℝ} {m : ℕ} {U A B C D Z : Edge n} {i j : Fin n}
variable {w h a b c d : List ℕ}

/-- Widths, and the numbers of chosen points in them, are both listed
    from the last block of the ground set towards the first. -/
def valid : List ℕ → List ℕ → Bool
  | [],[] => true
  | m::v,k::u => decide (k ≤ m) && valid v u
  | _,_ => false

def coeff : List ℕ → List ℕ → ℕ
  | [],[] => 1
  | m::v,k::u => m.choose k * coeff v u
  | _,_ => 0

def forced : List ℕ → List ℕ → Bool
  | [],[] => true
  | _::v,k::u => decide (4*(k+u.sum) ≤ v.sum+1) && forced v u
  | _,_ => false

def accommodates : List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → Bool
  | [],[],[],[],[] => true
  | m::v,i::l,j::u,k::s,t::p => decide (i+j+k+t ≤ m) && accommodates v l u s p
  | _,_,_,_,_ => false

def belt (n m : ℕ) (v : List ℕ) := segment n (m+v.sum) \ segment n v.sum
def joinParts (t : Edge n × Edge n) := t.1 ∪ t.2

def tiles (n : ℕ) : List ℕ → List ℕ → Family n
  | [],[] => {∅}
  | m::v,k::u => (((belt n m v).powersetCard k) ×ˢ tiles n v u).image joinParts
  | _,_ => ∅

lemma valid_step : valid (m::w) (k::a) = true ↔ k ≤ m ∧ valid w a = true := by
  simp [valid]

lemma belt_count (s : m+w.sum ≤ n) : (belt n m w).card = m := by
  have sub : segment n w.sum ⊆ segment n (m+w.sum) :=
    fun _ e => segment_mem.mpr (by have := segment_mem.mp e;omega)
  rw [belt,card_sdiff_of_subset sub,segment_count s,segment_count (by omega)]
  omega

lemma belt_sep (u : A ⊆ belt n m w) (v : B ⊆ segment n w.sum) : Disjoint A B :=
  disjoint_left.mpr fun _ e f => (mem_sdiff.mp (u e)).2 (v f)

lemma split_tiles : A ∈ tiles n (m::w) (k::a) ↔
    ∃ B C, B ⊆ belt n m w ∧ B.card = k ∧ C ∈ tiles n w a ∧ B ∪ C = A := by
  rw [tiles]
  constructor
  · intro h
    obtain ⟨⟨B,C⟩,z,e⟩ := mem_image.mp h
    obtain ⟨b,c⟩ := mem_product.mp z
    exact ⟨B,C,(mem_powersetCard.mp b).1,(mem_powersetCard.mp b).2,c,e⟩
  · rintro ⟨B,C,u,v,c,rfl⟩
    exact mem_image.mpr ⟨(B,C),mem_product.mpr ⟨mem_powersetCard.mpr ⟨u,v⟩,c⟩,rfl⟩

lemma tile_bounds (t : A ∈ tiles n w a) :
    A ⊆ segment n w.sum ∧ A.card = a.sum := by
  induction w generalizing a A with
  | nil =>
    cases a with
    | nil =>
      have : A = ∅ := mem_singleton.mp t
      simp [this]
    | cons => exact (notMem_empty _ t).elim
  | cons m w ih =>
    cases a with
    | nil => exact (notMem_empty _ t).elim
    | cons k a =>
      obtain ⟨B,C,u,v,c,rfl⟩ := split_tiles.mp t
      have g := ih c
      rw [List.sum_cons,List.sum_cons,card_union_of_disjoint (belt_sep u g.1),v,g.2]
      refine ⟨union_subset (u.trans sdiff_subset) ?_,rfl⟩
      intro i e
      exact segment_mem.mpr (by have := segment_mem.mp (g.1 e);omega)

lemma recovered (b : B ⊆ belt n m w) (c : C ⊆ segment n w.sum) :
    (B ∪ C) \ segment n w.sum = B ∧ (B ∪ C) ∩ segment n w.sum = C := by
  have h {i} (e : i ∈ B) : i ∉ segment n w.sum := (mem_sdiff.mp (b e)).2
  constructor
  · ext i
    rw [mem_sdiff,mem_union]
    exact ⟨fun f => f.1.resolve_right (fun v => f.2 (c v)),fun f => ⟨.inl f,h f⟩⟩
  · ext i
    rw [mem_inter,mem_union]
    exact ⟨fun f => f.1.resolve_left (fun v => h v f.2),fun f => ⟨.inr f,c f⟩⟩

lemma join_inj (n m k : ℕ) (w a : List ℕ) :
    Set.InjOn joinParts (↑(((belt n m w).powersetCard k) ×ˢ tiles n w a) :
      Set (Edge n × Edge n)) := by
  rintro ⟨A,B⟩ ab ⟨C,D⟩ cd e
  obtain ⟨s,t⟩ := mem_product.mp ab
  obtain ⟨u,v⟩ := mem_product.mp cd
  obtain ⟨l,r⟩ := recovered (mem_powersetCard.mp s).1 (tile_bounds t).1
  obtain ⟨l',r'⟩ := recovered (mem_powersetCard.mp u).1 (tile_bounds v).1
  change A ∪ B = C ∪ D at e
  simp only at l r l' r'
  rw [e,l'] at l
  rw [e,r'] at r
  exact Prod.ext l.symm r.symm

lemma tile_count (s : w.sum ≤ n) (v : valid w a = true) :
    (tiles n w a).card = coeff w a ∧ 0 < coeff w a := by
  induction w generalizing a with
  | nil =>
    cases a with
    | nil => simp [tiles,coeff]
    | cons => contradiction
  | cons m w ih =>
    cases a with
    | nil => contradiction
    | cons k a =>
      rw [List.sum_cons] at s
      obtain ⟨km,u⟩ := valid_step.mp v
      obtain ⟨e,pos⟩ := ih (by omega) u
      rw [tiles,coeff,card_image_of_injOn (join_inj _ _ _ _ _),card_product,card_powersetCard,
        belt_count s,e]
      exact ⟨rfl,Nat.mul_pos (Nat.choose_pos km) pos⟩

lemma tile_unique (p : A ∈ tiles n w a) (q : A ∈ tiles n w b) : a = b := by
  induction w generalizing A a b with
  | nil =>
    cases a <;> cases b <;> simp [tiles] at p q ⊢
  | cons m w ih =>
    cases a with
    | nil => exact (notMem_empty _ p).elim
    | cons k a =>
      cases b with
      | nil => exact (notMem_empty _ q).elim
      | cons l b =>
        obtain ⟨B,C,u,v,c,rfl⟩ := split_tiles.mp p
        obtain ⟨D,E,y,z,e,f⟩ := split_tiles.mp q
        obtain ⟨g,h⟩ := recovered u (tile_bounds c).1
        obtain ⟨g',h'⟩ := recovered y (tile_bounds e).1
        rw [f,g] at g'
        rw [f,h] at h'
        subst D E
        rw [ih c e,← v,← z]

#print axioms Four.LP.Blocks.tile_bounds
#print axioms Four.LP.Blocks.tile_count
#print axioms Four.LP.Blocks.tile_unique

end LP.Blocks

end Four
