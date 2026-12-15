import ListasMixtas
import Bloqueo

open Finset Erdos1020Proof
namespace Four.Next
variable {n t r k : ℕ} {K : Edge n} {F : Family n}
set_option maxHeartbeats 1300000
set_option Elab.async false

/-- K is the union of the two exterior members. Free points are outside
    K and the three distinguished centres. -/
structure Chart (K : Edge n) (t : ℕ) where
  c : Fin 3 ↪ Fin n
  f : Fin t ↪ Fin n
  cm : ∀ i, c i ∈ segment n 3
  dis : Disjoint K (segment n 3)
  out : ∀ i, f i ∉ K ∪ segment n 3

namespace Chart
variable (d : Chart K t) {i j : Fin 3} {v w : Edge t} {P Q : Edge n}

def petal (i : Fin 3) (v : Edge t) := insert (d.c i) (v.map d.f)
def holes (F : Family n) (P : Edge n) (r : ℕ) (i : Fin 3) :=
  ((univ : Edge t).powersetCard r).filter (fun v => P ∪ d.petal i v ∉ F)
def group (F : Family n) (P : Edge n) (r : ℕ) :=
  univ.biUnion (fun i => (d.holes F P r i).image (fun v => P ∪ d.petal i v))

lemma hmem : v ∈ d.holes F P r i ↔ v.card = r ∧ P ∪ d.petal i v ∉ F := by
  simp [holes]

theorem hcard (F : Family n) (P : Edge n) (r : ℕ) :
    ∀ i, ∀ e ∈ d.holes F P r i, e.card = r := fun _ _ h => (d.hmem.mp h).1

lemma away (v : Edge t) : Disjoint (v.map d.f) (K ∪ segment n 3) := by
  apply disjoint_left.mpr
  intro x hx
  obtain ⟨z,_,rfl⟩ := mem_map.mp hx
  exact d.out z

lemma dc (i : Fin 3) (v : Edge t) : d.c i ∉ v.map d.f :=
  fun h => disjoint_left.mp (d.away v) h (mem_union_right _ (d.cm i))

lemma dk (i : Fin 3) (v : Edge t) : Disjoint K (d.petal i v) :=
  disjoint_insert_right.mpr ⟨fun h => disjoint_left.mp d.dis h (d.cm i),
    (disjoint_union_right.mp (d.away v)).1.symm⟩

lemma petals (ne : i ≠ j) (hw : Disjoint v w) : Disjoint (d.petal i v) (d.petal j w) := by
  apply disjoint_insert_left.mpr
  exact ⟨fun h => d.dc i w ((mem_insert.mp h).resolve_left (d.c.injective.ne ne)),
    disjoint_insert_right.mpr ⟨d.dc j v,(disjoint_map d.f).mpr hw⟩⟩

lemma piece_eq (hp : P ⊆ K) (hq : Q ⊆ K)
    (h : P ∪ d.petal i v = Q ∪ d.petal j w) : P = Q := by
  apply Subset.antisymm
  · intro x hx
    have hh := h ▸ (mem_union_left (d.petal i v) hx : x ∈ P ∪ d.petal i v)
    exact (mem_union.mp hh).resolve_right (disjoint_left.mp (d.dk j w) (hp hx))
  · intro x hx
    have hh := h.symm ▸ (mem_union_left (d.petal j w) hx : x ∈ Q ∪ d.petal j w)
    exact (mem_union.mp hh).resolve_right (disjoint_left.mp (d.dk i v) (hq hx))

lemma prefix_eq (hp : P ⊆ K) (h : P ∪ d.petal i v = P ∪ d.petal j w) :
    d.petal i v = d.petal j w := by
  ext x
  constructor
  · intro hx
    have hh := h ▸ (mem_union_right P hx : x ∈ P ∪ d.petal i v)
    exact (mem_union.mp hh).resolve_left (fun u => disjoint_left.mp (d.dk i v) (hp u) hx)
  · intro hx
    have hh := h.symm ▸ (mem_union_right P hx : x ∈ P ∪ d.petal j w)
    exact (mem_union.mp hh).resolve_left (fun u => disjoint_left.mp (d.dk j w) (hp u) hx)

lemma gmem {A : Edge n} :
    A ∈ d.group F P r ↔ ∃ i v, v ∈ d.holes F P r i ∧ P ∪ d.petal i v = A := by
  simp [group]

theorem gcard (hp : P ⊆ K) (F : Family n) (r : ℕ) :
    (d.group F P r).card = ∑ i, (d.holes F P r i).card := by
  let L (i) := (d.holes F P r i).image (fun v => P ∪ d.petal i v)
  have sep : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint L := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    obtain ⟨w,_,he⟩ := mem_image.mp hy
    have eq := d.prefix_eq hp he.symm
    have hi : d.c i ∈ d.petal j w := eq ▸ (mem_insert_self _ _ : d.c i ∈ d.petal i v)
    exact d.dc i w ((mem_insert.mp hi).resolve_left (d.c.injective.ne ne))
  have inj (i : Fin 3) : Function.Injective (fun v => P ∪ d.petal i v) := by
    intro v w h
    have e := congrArg (fun z : Edge n => z.erase (d.c i)) (d.prefix_eq hp h)
    simp only [petal,erase_insert (d.dc i _)] at e
    exact map_injective d.f e
  unfold group
  rw [card_biUnion sep]
  exact sum_congr rfl fun i _ => card_image_of_injective _ (inj i)

lemma gsep (hp : P ⊆ K) (hq : Q ⊆ K) (ne : P ≠ Q) (F : Family n) (r k : ℕ) :
    Disjoint (d.group F P r) (d.group F Q k) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,v,_,rfl⟩ := d.gmem.mp hx
  obtain ⟨j,w,_,e⟩ := d.gmem.mp hy
  exact ne (d.piece_eq hp hq e.symm)

lemma gsub (hp : P ⊆ K) (F : Family n) (sz : P.card + (r+1) = k) :
    d.group F P r ⊆ meetFamily (segment n 3) k \ F := by
  intro x hx
  obtain ⟨i,v,hv,rfl⟩ := d.gmem.mp hx
  obtain ⟨a,b⟩ := d.hmem.mp hv
  refine mem_sdiff.mpr ⟨meet_mem.mpr ⟨?_,fun u =>
    disjoint_left.mp u (mem_union_right _ (mem_insert_self _ _)) (d.cm i)⟩,b⟩
  rw [card_union_of_disjoint (Disjoint.mono_left hp (d.dk i v)),petal,
    card_insert_of_notMem (d.dc i v),card_map,a,sz]

end Chart
end Four.Next
