import Corolarios
import Cuentas
import Saturadas
import FactorParticion
import FactorReal

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



/-- The nontrivial problem in the reference supremum convention, and
    the exact right-hand side of Conjecture 3 for matching number three. -/
theorem frankl_kupavskii (hr : 3 ≤ r) (hr' : r ≤ 6) (hn : 4*r ≤ n) :
    coveredOut n r = expected n r ∧ coveredOut n r = fkValue n r := by
  have v := (restricted_matching hr hr' hn).1
  have e := use_covered (by omega) v
  exact ⟨e,e.trans (fk_identity hr hn v).symm⟩

/-- Frankl--Kupavskii (21) with the matching number constrained to
    exactly 3. This also identifies every equality case. -/
theorem conjecture_three (hr : 3 ≤ r) (hr' : r ≤ 6) (hn : 4*r ≤ n) :
    exactlyThree n r = fkValue n r ∧ exactlyThree n r = coveredOut n r ∧
    ∀ F : Finset (Finset (Fin n)),
    ((∀ a ∈ F, a.card = r) ∧ F.HasHypergraphMatching 3 ∧ ¬F.HasHypergraphMatching 4 ∧
      (∀ C : Finset (Fin n), C.card = 3 → ∃ A ∈ F, Disjoint A C) ∧
      F.card = exactlyThree n r) ↔ Models F r := by
  have v := restricted_matching hr hr' hn
  have e := exact_matching_number (by omega) hn v.1
  exact ⟨e.trans (fk_identity hr hn v.1).symm,e.trans (use_covered (by omega) v.1).symm,
    models_three hr hn v⟩

#print axioms conjecture_three

theorem six_table (hn : 24 ≤ n) :
    coveredOut n 6 =
      if n ≤ 25 then 100947 else n.choose 6 - (n-3).choose 6 + 1 - (n-9).choose 5 :=
  rank_six_value hn (restricted6 n hn)

theorem six_pair :
    Erdos1020.f 25 6 4 = 102487 ∧ coveredOut 25 6 = 100947 := by
  refine ⟨f25,?_⟩
  rw [six_table (by decide),if_pos (by decide)]

theorem six_classification (hn : 24 ≤ n) (F : Finset (Finset (Fin n))) :
    ((∀ a ∈ F, (a : Finset (Fin n)).card = 6) ∧ ¬F.HasHypergraphMatching 4 ∧
      (∀ C : Finset (Fin n), C.card = 3 → ∃ a ∈ F, Disjoint a C) ∧ F.card = coveredOut n 6) ↔
    if n ≤ 25 then
      ∃ U : Finset (Fin n), U.card = 23 ∧
        ∀ a : Finset (Fin n), a ∈ F ↔ a.card = 6 ∧ a ⊆ U
    else
      ∃ (L : Finset (Fin n)) (c : Fin n) (E : Finset (Fin n)),
        L.card = 2 ∧ c ∉ L ∧ E.card = 6 ∧ Disjoint E (insert c L) ∧
        ∀ a : Finset (Fin n), a ∈ F ↔ a.card = 6 ∧
          (¬Disjoint a L ∨ (c ∈ a ∧ ¬Disjoint a E) ∨ a = E) :=
  literal_rank_six hn (restricted6 n hn) F


/-- The number of maximizers on the labelled ground set. -/
theorem restricted_counts (hr : 3 ≤ r) (hr' : r ≤ 6) (hn : 4*r ≤ n) :
    (restrictedLayer n r (coveredOut n r)).card = population n r :=
  number_at_maximum hr hn (restricted_matching hr hr' hn)

theorem count26 :
    (restrictedLayer 26 6 123096).card = 787386600 :=
  twenty_six_count (restricted6 26 (by decide))

#print axioms restricted_counts
#print axioms count26

#print axioms frankl_kupavskii
#print axioms six_table
#print axioms six_pair
#print axioms six_classification

/-- Sharp constants and equality over the real numbers. -/
theorem real_factor (hr : 3 ≤ r) (hu : r ≤ 6) (K : ℝ) :
    Works r K ↔ 1 + 2 * ((4*r-4).choose r:ℝ) /
      ((star (4*r+1) r - (4*r-1).choose r : ℕ):ℝ) ≤ K :=
  works_exact hr hu (sharp_stability hr hu) K

theorem real_equality (hr : 3 ≤ r) (hu : r ≤ 6) (hn : 4*r+1 ≤ n)
    (F : Finset (Finset (Fin n))) (u : ∀ a ∈ F, a.card = r) (d : ¬ F.HasHypergraphMatching 4) :
    Attains F r ↔ (∃ C : Edge n, C.card = 3 ∧ F = meetFamily C r) ∨
      (n = 4*r+1 ∧ CompleteType F r) :=
  (attains_exact hr hu hn (sharp_stability hr hu) (F:=F) ⟨u,d⟩).trans
    (stability_equality hr hu hn F ⟨u,d⟩)

#print axioms real_factor
#print axioms real_equality

end Four

/-!
Statement checks in the language of indexed choices.  The conclusions use finite sets of people
and indexed choices of four groups, with no reference to shifts, cell
profiles, extremalNumber, or any of the paper's optimization predicates.
-/

namespace StatementCheck

variable {n : ℕ}

def overlap (F : Finset (Finset (Fin n))) : Prop :=
  ∀ g : Fin 4 → Finset (Fin n), (∀ i, g i ∈ F) →
     ∃ i j : Fin 4, i ≠ j ∧ ∃ p, p ∈ g i ∧ p ∈ g j

theorem overlap_iff (F : Finset (Finset (Fin n))) (h : ∀ a ∈ F, a.card = 6) :
    overlap F ↔ ¬ HasMatching F 4 := by
  constructor
  · intro over
    rintro ⟨M,sub,num,ds⟩
    let idx := (Finset.equivFinOfCardEq num).symm
    obtain ⟨i,j,ne,p,hi,hj⟩ :=
      over (fun i => (idx i).val) (fun i => sub (idx i).property)
    have diff : (idx i).val ≠ (idx j).val :=
      fun e => ne (idx.injective (Subtype.ext e))
    exact disjoint_left.mp (ds (idx i).property (idx j).property diff) hi hj
  · intro nom g inF
    by_contra miss
    have sep : ∀ i j : Fin 4, i ≠ j → Disjoint (g i) (g j) :=
      fun i j neq => disjoint_left.mpr fun p hp hp' => miss ⟨i,j,neq,p,hp,hp'⟩
    have inj : Function.Injective g := by
      intro i j eq
      by_contra diff
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (g i).card by rw [h _ (inF i)]; decide)
      exact disjoint_left.mp (sep i j diff) hp (eq ▸ hp)
    apply nom
    refine ⟨univ.image g, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact inF i
    · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
    · intro a ha b hb neq
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact sep i j (fun e => neq (congrArg g e))

/-- The maximum is attainable, and every allowed list has at most this many groups. -/
theorem six_sets (n : ℕ) :
    IsGreatest {m : ℕ | ∃ F : Finset (Finset (Fin n)),
        (∀ a ∈ F, a.card = 6) ∧ overlap F ∧ F.card = m}
      (if n < 24 then n.choose 6 else
        max ((23 : ℕ).choose 6) (n.choose 6 - (n-3).choose 6)) := by
  obtain ⟨ub,G,u,d,eq⟩ := Four.erdos6 n
  refine ⟨⟨G,u,(overlap_iff G u).mpr d,eq⟩, ?_⟩
  rintro m ⟨F,v,w,rfl⟩
  exact ub F v ((overlap_iff F v).mp w)

/-- The list is optimal exactly when it contains all and only groups meeting a fixed triple. -/
theorem equality (hn : 25 ≤ n) (F : Finset (Finset (Fin n)))
    (h : ∀ a ∈ F, a.card = 6) (o : overlap F) :
    F.card = n.choose 6 - (n-3).choose 6 ↔
      ∃ C : Finset (Fin n), C.card = 3 ∧ ∀ a : Finset (Fin n),
        a ∈ F ↔ a.card = 6 ∧ ∃ p ∈ a, p ∈ C := by
  rw [Four.extremizers6 hn h ((overlap_iff F h).mp o)]
  simp only [disjoint_left, not_forall, not_not, exists_prop]

/-- No set of at most three people meets all groups. -/
def no_three (F : Finset (Finset (Fin n))) : Prop :=
  ∀ C : Finset (Fin n), C.card ≤ 3 → ∃ A ∈ F, ∀ p ∈ A, p ∉ C

theorem no_three_iff (F : Finset (Finset (Fin n))) :
    no_three F ↔ Four.LargeCover F := by
  constructor
  · intro test C le cover
    obtain ⟨A,h,d⟩ := test C le
    exact cover A h (disjoint_left.mpr fun p hp => d p hp)
  · intro h C le
    by_contra bad
    apply h C le
    intro A a ds
    exact bad ⟨A,a,fun _ ha => disjoint_left.mp ds ha⟩

theorem restricted_bound {m : ℕ} (cert : Four.NontrivialValue n 6 m) :
    IsGreatest {b : ℕ | ∃ F : Finset (Finset (Fin n)),
        (∀ a ∈ F, a.card = 6) ∧ overlap F ∧ no_three F ∧ F.card = b} m := by
  obtain ⟨ub,G,L,c,eq⟩ := cert
  refine ⟨⟨G,L.unif,(overlap_iff G L.unif).mpr L.free,
    (no_three_iff G).mpr c,eq⟩, ?_⟩
  rintro b ⟨F,u,o,nc,rfl⟩
  exact ub F ⟨u,(overlap_iff F u).mp o⟩ ((no_three_iff F).mp nc)

/-- The maximum under the additional cover restriction, including attainment. -/
theorem six_restricted (hn : 24 ≤ n) :
    IsGreatest {b : ℕ | ∃ F : Finset (Finset (Fin n)),
        (∀ a ∈ F, a.card = 6) ∧ overlap F ∧ no_three F ∧ F.card = b}
      (if n ≤ 25 then 100947 else n.choose 6 - (n-3).choose 6 + 1 - (n-9).choose 5) := by
  have v := Four.restricted6 n hn
  rw [← Four.rank_six_value hn v, Four.use_covered (by omega) v.1]
  exact restricted_bound v.1

end StatementCheck

#print axioms StatementCheck.overlap_iff
#print axioms StatementCheck.six_sets
#print axioms StatementCheck.equality
#print axioms StatementCheck.no_three_iff
#print axioms StatementCheck.six_restricted
