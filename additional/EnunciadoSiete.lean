import NumeroSiete

open Finset Erdos1020Proof Four Four.Next
namespace SevenCheck
set_option maxHeartbeats 1300000
set_option Elab.async false

variable {n : ℕ}

def overlap (F : Finset (Finset (Fin n))) : Prop :=
  ∀ g : Fin 4 → Finset (Fin n), (∀ i, g i ∈ F) →
     ∃ i j : Fin 4, i ≠ j ∧ ∃ p, p ∈ g i ∧ p ∈ g j

theorem overlap_iff (F : Finset (Finset (Fin n))) (h : ∀ a ∈ F, a.card = 7) :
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
theorem seven_sets (v : Base29 1) (n : ℕ) :
    IsGreatest {m : ℕ | ∃ F : Finset (Finset (Fin n)),
        (∀ a ∈ F, a.card = 7) ∧ overlap F ∧ F.card = m}
      (if n < 28 then n.choose 7 else
        max ((27 : ℕ).choose 7) (n.choose 7 - (n-3).choose 7)) := by
  obtain ⟨ub,G,u,d,eq⟩ := rank_seven_iff.mpr (to_ordinary v) n
  refine ⟨⟨G,u,(overlap_iff G u).mpr d,eq⟩, ?_⟩
  rintro m ⟨F,v,w,rfl⟩
  exact ub F v ((overlap_iff F v).mp w)

/-- The list is optimal exactly when it contains all and only groups meeting a fixed triple. -/
theorem equality (v : Base29 1) (hn : 29 ≤ n) (F : Finset (Finset (Fin n)))
    (h : ∀ a ∈ F, a.card = 7) (o : overlap F) :
    F.card = n.choose 7 - (n-3).choose 7 ↔
      ∃ C : Finset (Fin n), C.card = 3 ∧ ∀ a : Finset (Fin n),
        a ∈ F ↔ a.card = 7 ∧ ∃ p ∈ a, p ∈ C := by
  change F.card = star n 7 ↔ _
  rw [seven_shapes v hn ⟨h, (overlap_iff F h).mp o⟩]
  have sub (C : Finset (Fin n)) :
      F = meetFamily C 7 ↔ ∀ a : Finset (Fin n),
        a ∈ F ↔ a.card = 7 ∧ ∃ p ∈ a, p ∈ C := by
    simp only [Finset.ext_iff,meet_mem,disjoint_left,not_forall,not_not,exists_prop]
  simp only [sub]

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

theorem restricted_bound {m : ℕ} (cert : Four.NontrivialValue n 7 m) :
    IsGreatest {b : ℕ | ∃ F : Finset (Finset (Fin n)),
        (∀ a ∈ F, a.card = 7) ∧ overlap F ∧ no_three F ∧ F.card = b} m := by
  obtain ⟨ub,G,L,c,eq⟩ := cert
  refine ⟨⟨G,L.unif,(overlap_iff G L.unif).mpr L.free,
    (no_three_iff G).mpr c,eq⟩, ?_⟩
  rintro b ⟨F,u,o,nc,rfl⟩
  exact ub F ⟨u,(overlap_iff F u).mp o⟩ ((no_three_iff F).mp nc)

theorem restricted (v : Base29 1) (hn : 35 ≤ n) :
    IsGreatest {b : ℕ | ∃ F : Finset (Finset (Fin n)),
        (∀ a ∈ F, a.card = 7) ∧ overlap F ∧ no_three F ∧ F.card = b}
      (n.choose 7 - (n-3).choose 7 + 1 - (n-10).choose 6) :=
  restricted_bound (seven_hm_value v hn)

#print axioms seven_sets
#print axioms equality
#print axioms restricted
end SevenCheck
