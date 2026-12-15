import Ancla
import TercioReal

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

open scoped Classical
variable {U A B C D Z : Edge n} {i j : Fin n}

def badMax (r : ℕ) := (3*r-4).choose (r-4)

lemma bad_count (h : 5 ≤ n) (s : U.card = 3*r) :
    ((U.powersetCard r).filter (fun A => band4 n ⊆ A)).card ≤ badMax r := by
  let V := band4 n
  let H := (U.powersetCard r).filter (fun A => V ⊆ A)
  have v : V.card = 4 := band4_card h
  by_cases sub : V ⊆ U
  · have eq : ((U \ V).powersetCard (r-4)).card = badMax r := by
      rw [card_powersetCard,card_sdiff_of_subset sub,s,v,badMax]
    rw [← eq]
    apply card_le_card_of_injOn (fun A => A \ V)
    · intro A a
      obtain ⟨p,q⟩ := mem_filter.mp a
      obtain ⟨i,e⟩ := mem_powersetCard.mp p
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left _ i,?_⟩
      rw [card_sdiff_of_subset q,e,v]
    · intro A a B b e
      have z := congrArg (fun T => T ∪ V) e
      have l : V ⊆ A := (mem_filter.mp a).2
      have j : V ⊆ B := (mem_filter.mp b).2
      simpa only [sdiff_union_of_subset l,sdiff_union_of_subset j] using z
  · have no : H = ∅ := by
      apply eq_empty_of_forall_notMem
      intro A a
      obtain ⟨p,q⟩ := mem_filter.mp a
      exact sub (q.trans (mem_powersetCard.mp p).1)
    change H.card ≤ _
    rw [no,card_empty]
    exact Nat.zero_le _

lemma partner_count (hr : 0 < r) (hn : 4*r = n) (a : A ∈ interiorLayer i r) :
    ((throughLayer i r).filter (fun Z => Disjoint A Z)).card = partners r := by
  obtain ⟨s,h⟩ := mem_core.mp a
  let W := (univ : Edge n) \ insert i A
  let H := W.powersetCard (r-1)
  have size : W.card = 3*r-1 := by
    rw [show W = _ from rfl,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,card_insert_of_notMem h,s]
    omega
  have t {U : Edge n} (u : U ∈ H) : i ∉ U :=
    fun m => (mem_sdiff.mp ((mem_powersetCard.mp u).1 m)).2 (mem_insert_self _ _)
  have eq : (throughLayer i r).filter (fun Z => Disjoint A Z) =
      H.image (fun U => insert i U) := by
    ext Z
    constructor
    · intro z
      obtain ⟨zz,d⟩ := mem_filter.mp z
      obtain ⟨sz,iz⟩ := mem_rim.mp zz
      refine mem_image.mpr ⟨Z.erase i,mem_powersetCard.mpr ⟨?_,?_⟩,insert_erase iz⟩
      · intro w hw
        obtain ⟨ne,k⟩ := mem_erase.mp hw
        exact mem_sdiff.mpr ⟨mem_univ _,fun j =>
          disjoint_left.mp d ((mem_insert.mp j).resolve_left ne) k⟩
      · rw [card_erase_of_mem iz,sz]
    · intro z
      obtain ⟨B,hb,rfl⟩ := mem_image.mp z
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp hb
      refine mem_filter.mpr ⟨mem_rim.mpr ⟨?_,mem_insert_self _ _⟩,
        disjoint_insert_right.mpr ⟨h,?_⟩⟩
      · rw [card_insert_of_notMem (t hb),sz,Nat.sub_add_cancel hr]
      · exact disjoint_left.mpr fun _ l q =>
          (mem_sdiff.mp (sub q)).2 (mem_insert_of_mem l)
  have inj : Set.InjOn (fun U => insert i U) (↑H : Set (Edge n)) := by
    intro X a Y b eq
    simpa only [erase_insert (t a),erase_insert (t b)] using
      congrArg (fun T : Edge n => T.erase i) eq
  rw [eq,card_image_of_injOn inj,show H = _ from rfl,card_powersetCard,size,partners]

#print axioms Four.LP.bad_count
#print axioms Four.LP.partner_count

end LP

end Four
