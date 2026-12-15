import Propagar

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}

def compactMargin (n r m : ℕ) (a : State) (rows : List Row) : Bool :=
  beforeRun n r m a && match runRows n rows a with
    | none => false
    | some b => tight n r m b

theorem compactMargin_sound {m : ℕ} {a : State} {rows : List Row} (hn : 3 ≤ n)
    (test : compactMargin n r m a rows = true) : Stable n r := by
  rw [compactMargin,Bool.and_eq_true] at test
  intro F G
  have ha := beginProof F test.1
  have e := test.2
  split at e
  · contradiction
  · next b he => exact exactMargin hn G (runRows_sound G ha rows he) e

theorem combineMargin {a b : Sheet} {i j : ℕ}
    (h : a.adjusted n = i) (k : b.adjusted n = j) :
    Sheet.adjusted n (.fork a b) = i+j := by
  subst i; subst j; rfl

theorem closeMargin {m D b y c : ℕ} {t : Sheet}
    (h : afterRun n r m D b ⟨t,y⟩ = true)
    (ha : t.adjusted n = c) (hb : Nat.ble (y+c) (99500000 * star n r) = true) :
    tight n r m ⟨t,y⟩ = true := by
  simp only [afterRun,Bool.and_eq_true] at h
  simp only [tight,Bool.and_eq_true,ha,h.1,hb,and_self]

set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option Elab.async false

/-- Each of the six possible outside pairs uses eight completions. -/
def cyclic : List Row := [
  .four 13000000 7 123 51 45 0 0 0,
  .four 13000000 7 115 29 121 0 0 0,
  .four 13000000 7 61 5 1 0 0 0,
  .four 13000000 7 37 33 38 0 0 0,
  .four 13000000 7 17 22 34 0 0 0,
  .four 13000000 7 54 18 4 0 0 0,
  .four 13000000 7 50 36 27 0 0 0,
  .four 13000000 7 20 59 19 0 0 0,
  .four 13000000 43 55 51 45 0 0 0,
  .four 13000000 43 115 29 121 0 0 0,
  .four 13000000 43 61 5 1 0 0 0,
  .four 13000000 43 37 33 38 0 0 0,
  .four 13000000 43 17 22 34 0 0 0,
  .four 13000000 43 54 18 4 0 0 0,
  .four 13000000 43 50 36 39 0 0 0,
  .four 13000000 43 20 23 19 0 0 0,
  .four 13000000 35 55 59 45 0 0 0,
  .four 13000000 35 123 29 121 0 0 0,
  .four 13000000 35 61 5 1 0 0 0,
  .four 13000000 35 37 33 38 0 0 0,
  .four 13000000 35 17 22 34 0 0 0,
  .four 13000000 35 54 18 4 0 0 0,
  .four 13000000 35 50 36 39 0 0 0,
  .four 13000000 35 20 23 27 0 0 0,
  .four 13000000 11 47 51 45 0 0 0,
  .four 13000000 11 115 29 121 0 0 0,
  .four 13000000 11 61 5 1 0 0 0,
  .four 13000000 11 37 33 38 0 0 0,
  .four 13000000 11 17 22 34 0 0 0,
  .four 13000000 11 54 18 4 0 0 0,
  .four 13000000 11 50 36 119 0 0 0,
  .four 13000000 11 20 15 19 0 0 0,
  .four 13000000 3 47 59 45 0 0 0,
  .four 13000000 3 123 29 121 0 0 0,
  .four 13000000 3 61 5 1 0 0 0,
  .four 13000000 3 37 33 38 0 0 0,
  .four 13000000 3 17 22 34 0 0 0,
  .four 13000000 3 54 18 4 0 0 0,
  .four 13000000 3 50 36 119 0 0 0,
  .four 13000000 3 20 15 27 0 0 0,
  .four 13000000 125 47 23 45 0 0 0,
  .four 13000000 125 55 29 121 0 0 0,
  .four 13000000 125 61 5 1 0 0 0,
  .four 13000000 125 37 33 38 0 0 0,
  .four 13000000 125 17 22 34 0 0 0,
  .four 13000000 125 54 18 4 0 0 0,
  .four 13000000 125 50 36 119 0 0 0,
  .four 13000000 125 20 15 39 0 0 0]

lemma stable_base2 : Stable 13 2 :=
  compactMargin_sound (by decide) (m:=4797324681010433232961) (a:=init2) (rows:=cyclic) (by decide +kernel)

lemma stable_base3 : Stable 13 3 :=
  compactMargin_sound (by decide) (m:=4797324676611312717889) (a:=init3) (rows:=batch3) (by decide +kernel)

lemma stable_base4 : Stable 17 4 := by
  intro F G
  have h0 := beginProof F st4
  have h1 := runRows_sound G h0 b4_1 step4_1
  have h2 := runRows_sound G h1 b4_2 step4_2
  have h3 := runRows_sound G h2 b4_3 step4_3
  have h4 := runRows_sound G h3 b4_4 step4_4
  have h5 := runRows_sound G h4 b4_5 step4_5
  have h6 := runRows_sound G h5 b4_6 step4_6
  have h7 := runRows_sound G h6 b4_7 step4_7
  have h8 := runRows_sound G h7 b4_8 step4_8
  exact exactMargin (by decide) G h8 (by decide +kernel)

lemma stable2 : ∀ n ≥ 13, Stable n 2 :=
  spread (by decide) (by decide) (by decide) stable_base2 (fun n hn => singleton_margin (by omega))
lemma stable3 : ∀ n ≥ 13, Stable n 3 :=
  spread (by decide) (by decide) (by decide) stable_base3 stable2
lemma stable4 : ∀ n ≥ 17, Stable n 4 :=
  spread (by decide) (by decide) (by decide) stable_base4 (fun n hn => stable3 n (by omega))

#print axioms stable4
end Four
