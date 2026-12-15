import TableroMarcas

open Finset Erdos1020Proof
namespace Four.Next
variable {n t j : ℕ} {S K : Edge n} {F : Family n}
set_option maxHeartbeats 1500000
set_option Elab.async false

namespace Chart
variable (d : Chart K t)

def relabel (b : ℕ → Fin 3 → Edge t) (σ : Equiv.Perm (Fin t))
    (l : ℕ) (i : Fin 3) : Edge t := (b l i).map σ.toEmbedding

lemma average_tier (inc : S ⊆ K) (j : ℕ)
    (b : ℕ → Fin 3 → Edge t) (size : ∀ l i, (b l i).card = 5-l) :
    t.choose (5-j) * (∑ σ : Equiv.Perm (Fin t), markedCount S j (d.toll F (relabel b σ))) =
      Fintype.card (Equiv.Perm (Fin t)) * (d.tier F S j).card := by
  rw [d.tcard inc j]
  unfold markedCount
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro P hP
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [toll,relabel,(mem_powersetCard.mp hP).2]
  exact total_visits _ (d.hcard F P (5-j) i) (size j i)

include d in
theorem lower (cap : 15 ≤ t) (s : S.card = 4) (inc : S ⊆ K)
    (bl : ∀ R ∈ S.powersetCard 2, Blocks F (K \ R)) :
    markLoss t ≤ (meetFamily (segment n 3) 6 \ F).card := by
  have hc : 3*5 ≤ t := cap
  have ex (l : ℕ) (i : Fin 3) : ∃ v ⊆ bunch3 hc i, v.card = 5-l :=
    exists_subset_card_eq ((Nat.sub_le _ _).trans (bsize3 hc i).ge)
  choose b sub size using ex
  let c (σ : Equiv.Perm (Fin t)) (j : ℕ) := markedCount S j (d.toll F (relabel b σ))
  have per (σ : Equiv.Perm (Fin t)) :
      markLoss t ≤ t.choose 5 * c σ 0 + t.choose 4 * c σ 1 + t.choose 3 * c σ 2 := by
    have pr := d.charge s inc bl (relabel b σ) (fun l i => (card_map _).trans (size l i))
      (fun j l i u ne => (disjoint_map σ.toEmbedding).mpr
        (Disjoint.mono (sub j i) (sub l u) (bdis3 hc ne)))
    rw [show c σ 0 = ∑ i, d.toll F (relabel b σ) ∅ i by simp [c,markedCount]]
    exact marked_loss t s pr
  let p := Fintype.card (Equiv.Perm (Fin t))
  have v := sum_le_sum (s:=univ) (fun σ _ => per σ)
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,sum_add_distrib,
      ← mul_sum,← mul_sum,← mul_sum] at v
  have a (j) : t.choose (5-j) * (∑ σ, c σ j) = p * (d.tier F S j).card :=
    d.average_tier inc j b size
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p from Fintype.card_pos)
  refine le_trans ?_ (Nat.mul_le_mul_left p (d.tall inc))
  rw [mul_add,mul_add,← a 0,← a 1,← a 2]
  exact v
end Chart

theorem marked_holes (d : Disjoint K (segment n 3)) (sz : K.card + 3 + t = n)
    (cap : 15 ≤ t) (s : S.card = 4) (inc : S ⊆ K)
    (bl : ∀ R ∈ S.powersetCard 2, Blocks F (K \ R)) :
    markLoss t ≤ (meetFamily (segment n 3) 6 \ F).card := by
  have hn : 3 ≤ n := by omega
  let T := (univ : Edge n) \ (K ∪ segment n 3)
  have size : T.card = t := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),
      card_union_of_disjoint d,segment_count hn,card_univ,Fintype.card_fin]
    omega
  let e := (equivFinOfCardEq size).symm
  let c (i : Fin 3) : Fin n := ⟨i.val,i.isLt.trans_le hn⟩
  let grid : Chart K t := {
    c := ⟨c,fun _ _ h0 => Fin.ext (congrArg (fun x : Fin n => x.val) h0)⟩
    f := ⟨fun i => (e i).val,fun _ _ h0 => e.injective (Subtype.ext h0)⟩
    cm := fun i => segment_mem.mpr i.isLt
    dis := d
    out := fun i => (mem_sdiff.mp (e i).property).2 }
  exact grid.lower cap s inc bl

#print axioms marked_holes
end Four.Next


open Finset Erdos1020Proof
namespace Four.Next.MarkSharp
variable {n t j : ℕ} {S K C a T : Edge n} {F : Family n} {x : Fin n}
set_option maxHeartbeats 1500000
set_option Elab.async false

/-- No middle branch is needed in this range. -/
theorem ends (t : ℕ) :
    markLoss t = min (3*t.choose 5) (t.choose 5 + 4*t.choose 4 + 6*t.choose 3) := by
  unfold markLoss
  by_cases small : t ≤ 19
  · have h : t.choose 5 ≤ 3*t.choose 4 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 5 by decide)
      rw [Nat.choose_succ_right_eq]
      have h := Nat.mul_le_mul_left (t.choose 4) (show t-4 ≤ 15 by omega)
      omega
    omega
  · have h : 3*t.choose 4 ≤ t.choose 5 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 5 by decide)
      rw [Nat.choose_succ_right_eq]
      have h := Nat.mul_le_mul_left (t.choose 4) (show 15 ≤ t-4 by omega)
      omega
    have e : 3*t.choose 3 ≤ t.choose 4 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 4 by decide)
      rw [Nat.choose_succ_right_eq]
      have h := Nat.mul_le_mul_left (t.choose 3) (show 12 ≤ t-3 by omega)
      omega
    omega

/-- The non-centre points available outside the witness block. -/
def pool (C K : Edge n) := (univ : Edge n) \ (C ∪ K)

def choices (T : Edge n) (x : Fin n) (P : Edge n) :=
  (T.powersetCard (5-P.card)).image (fun V => ({x} : Edge n) ∪ P ∪ V)

lemma choices_le (h : T.card = t) (P : Edge n) :
    (choices T x P).card ≤ t.choose (5-P.card) := by
  apply card_image_le.trans
  rw [card_powersetCard,h]

lemma occurs (d : Disjoint K C) (size : a.card = 6) (hx : a ∩ C = {x}) :
    a ∈ choices (pool C K) x (a ∩ K) := by
  let V := a \ (C ∪ K)
  have both : ({x} : Edge n) ∪ (a ∩ K) ∪ V = a := by
    rw [← hx]
    ext z
    simp only [mem_union,mem_inter,V,mem_sdiff]
    tauto
  have nc : Disjoint ({x} : Edge n) (a ∩ K) := by
    rw [← hx]
    exact Disjoint.mono inter_subset_right inter_subset_right d.symm
  have dv : Disjoint (({x} : Edge n) ∪ (a ∩ K)) V := by
    rw [← hx]
    apply disjoint_left.mpr
    intro y hy hev
    exact (mem_sdiff.mp hev).2 ((union_subset_union inter_subset_right inter_subset_right) hy)
  have sz := congrArg card both
  rw [card_union_of_disjoint dv,card_union_of_disjoint nc,card_singleton,size] at sz
  refine mem_image.mpr ⟨V,mem_powersetCard.mpr ⟨?_,by omega⟩,both⟩
  exact sdiff_subset_sdiff (subset_univ a) (Subset.refl _)

lemma exclusive {b : Fin 3 → Edge n} (sz : C.card=3)
    (hits : ∀ i, ¬Disjoint (b i) C) (sep : ∀ i j, i ≠ j → Disjoint (b i) (b j)) :
    ∃ c : Fin 3 → Fin n, univ.image c=C ∧ ∀ i, b i ∩ C = {c i} := by
  have haveOne (i) := not_disjoint_iff.mp (hits i)
  choose c mem hc using haveOne
  have inj : Function.Injective c := by
    intro i j h
    by_contra ne
    exact disjoint_left.mp (sep i j ne) (mem i) (h.symm ▸ mem j)
  have cover : univ.image c = C := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i _ => hc i
    · rw [card_image_of_injective _ inj, card_univ,Fintype.card_fin,sz]
  refine ⟨c,cover,fun i => ?_⟩
  ext z
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨h,hc'⟩
    rw [← cover] at hc'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc'
    by_cases e : i=j
    · rw [e]
    exact (disjoint_left.mp (sep i j e) h (mem j)).elim
  · rintro rfl
    exact ⟨mem i,hc i⟩

def bare (C K : Edge n) := C.biUnion fun y => choices (pool C K) y ∅

def fixed (C K S : Edge n) (x : Fin n) (j : ℕ) :=
  (S.powersetCard j).biUnion fun P => choices (pool C K) x P

def cost (C K S : Edge n) (x : Fin n) :=
  fixed C K S x 0 ∪ fixed C K S x 1 ∪ fixed C K S x 2

lemma bare_le (sz : C.card=3) (h : (pool C K).card = t) :
    (bare C K).card ≤ 3*t.choose 5 := by
  apply card_biUnion_le.trans
  have g : (∑ _y ∈ C, t.choose 5) = 3*t.choose 5 := by rw [sum_const,sz,smul_eq_mul]
  exact (sum_le_sum (fun y _ => choices_le (x:=y) h ∅)).trans g.le

lemma fixed_le (s : S.card=4) (h : (pool C K).card = t) (j : ℕ) :
    (fixed C K S x j).card ≤ (4:ℕ).choose j * t.choose (5-j) := by
  apply card_biUnion_le.trans
  have g : (∑ _P ∈ S.powersetCard j, t.choose (5-j)) = (4:ℕ).choose j * t.choose (5-j) := by
    rw [sum_const,card_powersetCard,s,smul_eq_mul]
  refine le_trans (sum_le_sum ?_) g.le
  intro P hp
  have r := choices_le (x:=x) h P
  rwa [(mem_powersetCard.mp hp).2] at r

lemma cost_le (s : S.card=4) (h : (pool C K).card = t) :
    (cost C K S x).card ≤ t.choose 5 + 4*t.choose 4 + 6*t.choose 3 := by
  have a := fixed_le (x:=x) s h 0
  have b := fixed_le (x:=x) s h 1
  have e := fixed_le (x:=x) s h 2
  rw [show (4:ℕ).choose 0 = 1 by decide,one_mul] at a
  rw [show (4:ℕ).choose 1 = 4 by decide] at b
  rw [show (4:ℕ).choose 2 = 6 by decide] at e
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add a b)) e)


lemma blocked_bare (sz : C.card=3) (d : Disjoint K C) {R : Edge n} (hr : R.card=2) :
    Blocks (meetFamily C 6 \ bare C K) (K \ R) := by
  intro b avoid sep belongs
  have meet (i) := meet_mem.mp (mem_sdiff.mp (belongs i)).1
  obtain ⟨c,cov,one⟩ := exclusive sz (fun i => (meet i).2) sep
  have each (i) : ∃ y ∈ b i, y ∈ K := by
    by_contra neg
    have e : b i ∩ K = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y h
      exact neg ⟨y,(mem_inter.mp h).1,(mem_inter.mp h).2⟩
    have v := occurs d (meet i).1 (one i)
    rw [e] at v
    exact (mem_sdiff.mp (belongs i)).2 (mem_biUnion.mpr
      ⟨c i,cov ▸ mem_image_of_mem c (mem_univ i),v⟩)
  choose q hq hk using each
  have inj : Function.Injective q := by
    intro i j e
    by_contra ne
    exact disjoint_left.mp (sep i j ne) (hq i) (e.symm ▸ hq j)
  have incl : univ.image q ⊆ R := by
    apply image_subset_iff.mpr
    intro i _
    by_contra h
    exact disjoint_left.mp (avoid i) (mem_sdiff.mpr ⟨hk i,h⟩) (hq i)
  have h := card_le_card incl
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,hr] at h
  omega

lemma blocked_cost (sz : C.card=3) (d : Disjoint K C) (hx : x ∈ C)
    {R : Edge n} (hr : R ∈ S.powersetCard 2) :
    Blocks (meetFamily C 6 \ cost C K S x) (K \ R) := by
  intro b avoid sep belongs
  have meet (i) := meet_mem.mp (mem_sdiff.mp (belongs i)).1
  obtain ⟨c,cov,one⟩ := exclusive sz (fun i => (meet i).2) sep
  rw [← cov] at hx
  obtain ⟨i,_,e⟩ := mem_image.mp hx
  have eq := one i
  rw [e] at eq
  have sub : b i ∩ K ⊆ R := by
    intro y h
    by_contra neg
    exact disjoint_left.mp (avoid i) (mem_sdiff.mpr ⟨(mem_inter.mp h).2,neg⟩) (mem_inter.mp h).1
  obtain ⟨rs,ss⟩ := mem_powersetCard.mp hr
  have m : b i ∈ fixed C K S x (b i ∩ K).card :=
    mem_biUnion.mpr ⟨b i ∩ K,mem_powersetCard.mpr ⟨sub.trans rs,rfl⟩,occurs d (meet i).1 eq⟩
  apply (mem_sdiff.mp (belongs i)).2
  have k := card_le_card sub
  have cases : (b i ∩ K).card = 0 ∨ (b i ∩ K).card = 1 ∨ (b i ∩ K).card = 2 := by omega
  rcases cases with he|he|he
  · rw [he] at m
    exact mem_union_left _ (mem_union_left _ m)
  · rw [he] at m
    exact mem_union_left _ (mem_union_right _ m)
  · rw [he] at m
    exact mem_union_right _ m

lemma at_most (sz : C.card=3) (d : Disjoint K C) (s : S.card=4) (h : (pool C K).card=t) :
    ∃ B : Family n, B.card ≤ markLoss t ∧
      ∀ R ∈ S.powersetCard 2, Blocks (meetFamily C 6 \ B) (K \ R) := by
  rw [ends]
  rcases le_total (3*t.choose 5) (t.choose 5 + 4*t.choose 4 + 6*t.choose 3) with v|v
  · rw [min_eq_left v]
    exact ⟨bare C K,bare_le sz h,fun _ hr => blocked_bare sz d (mem_powersetCard.mp hr).2⟩
  · rw [min_eq_right v]
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<C.card by omega)
    exact ⟨cost C K S x,cost_le s h,fun _ hr => blocked_cost sz d hx hr⟩

/-- The lower bound with four marked points is sharp for every admissible
    tail size. Both constructions are subfamilies of the three stars. -/
theorem optimal (d : Disjoint K (segment n 3)) (sz : K.card + 3 + t = n)
    (cap : 15 ≤ t) (s : S.card = 4) (inc : S ⊆ K) :
    IsLeast {q : ℕ | ∃ H : Family n, H ⊆ meetFamily (segment n 3) 6 ∧
        (∀ R ∈ S.powersetCard 2, Blocks H (K \ R)) ∧
        (meetFamily (segment n 3) 6 \ H).card = q} (markLoss t) := by
  have hn : 3 ≤ n := by omega
  have v : (pool (segment n 3) K).card=t := by
    unfold pool
    rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint d.symm,
        segment_count hn,card_univ,Fintype.card_fin]
    omega
  obtain ⟨B,h,bl⟩ := at_most (segment_count hn) d s v
  constructor
  · refine ⟨_ ,sdiff_subset,bl,le_antisymm ?_ (marked_holes d sz cap s inc bl)⟩
    refine le_trans (card_le_card ?_) h
    intro a ha
    by_contra e
    exact (mem_sdiff.mp ha).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,e⟩)
  · rintro b ⟨H,_,g,rfl⟩
    exact marked_holes d sz cap s inc g

#print axioms ends
#print axioms optimal
end Four.Next.MarkSharp
