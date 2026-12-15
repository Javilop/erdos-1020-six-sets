import Enlace

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}

/-- Members not meeting the first three vertices. -/
def outs (F : Family n) : Family n := F.filter fun a => occ a 3 = 0

def Stable (n r : ℕ) : Prop :=
  ∀ F : Family n, Game F r → 199 * F.card + 2 * (outs F).card ≤ 199 * star n r

namespace Sheet
variable {F : Family n} {S : Sheet} {m : ℕ}

theorem normalTotal (uniform : ∀ a ∈ F, a.card = r) (V : S.valid n r m = true) (ord : S.sorted n m = true)
    (sz : S.size n = n.choose r) : S.mass F = 2^n * F.card := by
  have H := counted F V ord
  have sub : S.edges n ⊆ (univ : Finset (Fin n)).powersetCard r := by
    intro e he
    obtain ⟨p,hp,h,_,_⟩ := H.locate e he
    exact orbit_good hp h
  have eq := eq_of_subset_of_card_le sub (by rw [card_powersetCard,card_univ,Fintype.card_fin,H.count,sz])
  have id : ((S.edges n).filter (· ∈ F)) = F := by
    rw [eq]
    ext e
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => h.2, fun h => ⟨⟨subset_univ _,uniform e h⟩,h⟩⟩
  rw [H.eval]
  simp only [bit,← sum_filter,id]
  simp


def reward (p : Cell) : ℕ := if Nat.beq (dig p.lo 2) 0 then 100500000 else 99500000

def adjusted (n : ℕ) : Sheet → ℕ
  | .one p l b =>
      let need := reward p * wt n p + b - l
      if Nat.beq need 0 then 0 else if isZero n p then 0 else need
  | .fork a b => a.adjusted n + b.adjusted n

lemma weight_upper (F : Family n) (hn : 3 ≤ n) {p : Cell} (V : p.Valid n r m) :
    99500000 * score F p + 1000000 * score (outs F) p ≤ reward p * score F p := by
  unfold reward
  split
  · have le : score (outs F) p ≤ score F p := by
      apply sum_le_sum
      intro i _
      unfold bit
      split
      · next h => rw [if_pos (mem_filter.mp h).1]
      · exact Nat.zero_le _
    omega
  · next h =>
    have nz : p.low 3 ≠ 0 := by
      change dig p.lo 2 ≠ 0
      simpa [Nat.beq_eq] using h
    have z : score (outs F) p = 0 := by
      apply sum_eq_zero
      intro u _
      unfold bit
      apply if_neg
      intro hm
      have eq := (mem_filter.mp hm).2
      have hle := (V.bounds u 3 hn).1
      rw [V.occ_eq u 3 hn] at eq
      omega
    omega

lemma weightedPay (G : Game F r) (V : S.valid n r m = true) (hn : 3 ≤ n) :
    99500000 * (S.mass F : ℤ) + 1000000 * (S.mass (outs F) : ℤ) ≤
      S.value F + (S.adjusted n:ℤ) * 2^n := by
  induction S with
  | one p l b =>
    have main := pay G (S := .one p l b) V (reward p)
    have h := Nat.mul_le_mul_left (wt n p) (weight_upper F hn (r := r) (m := m) (p := p) V)
    have hz : (99500000 : ℤ) * ((wt n p : ℤ) * score F p) +
        1000000 * ((wt n p : ℤ) * score (outs F) p) ≤
        reward p * ((wt n p : ℤ) * score F p) := by
      rw [mul_add,mul_left_comm (wt n p) 99500000,mul_left_comm (wt n p) 1000000,
        mul_left_comm (wt n p) (reward p)] at h
      exact_mod_cast h
    simp only [mass,Nat.cast_mul] at main ⊢
    exact hz.trans main
  | fork a b u v =>
    simp only [valid,Bool.and_eq_true] at V
    simp only [mass,value,adjusted,Nat.cast_add,mul_add,add_mul]
    linarith only [u V.1,v V.2]

end Sheet

def tight (n r m : ℕ) (b : State) : Bool :=
  b.t.sorted n m && Nat.beq (b.t.size n) (n.choose r) &&
    Nat.ble (b.y + b.t.adjusted n) (99500000 * star n r)

lemma exactMargin {F : Family n} {m : ℕ} {a : State} (hn : 3 ≤ n)
    (G : Game F r) (ha : Bounded F r m a) (h : tight n r m a = true) :
    199 * F.card + 2 * (outs F).card ≤ 199 * star n r := by
  simp only [tight,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  have P := Sheet.weightedPay G ha.valid hn
  have u : ∀ a ∈ outs F, a.card = r := fun a hm => G.uniform _ (mem_filter.mp hm).1
  rw [Sheet.total G ha.valid h.1.1 h.1.2, Sheet.normalTotal u ha.valid h.1.1 h.1.2] at P
  push_cast at P
  have e : ((a.y:ℤ)+a.t.adjusted n)*2^n ≤ (99500000*(star n r:ℤ))*2^n := by
    exact_mod_cast Nat.mul_le_mul_right (2^n) h.2
  have fin : (2:ℤ)^n * (199 * F.card + 2 * (outs F).card) ≤
      (2:ℤ)^n * (199 * star n r) := by
    linarith only [P,e,ha.upper]
  have pos : (0:ℤ)<2^n := by positivity
  exact_mod_cast le_of_mul_le_mul_left fin pos

#print axioms exactMargin
end Four
