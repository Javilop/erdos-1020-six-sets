import NumeroOrdinario
import PreguntaJung
import Tabla3

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



theorem number_at_maximum (hr : 3 ≤ r) (hn : 4*r ≤ n) (v : Restricted n r) :
    (restrictedLayer n r (coveredOut n r)).card = population n r := by
  rw [use_covered (by omega) v.1]
  exact count_restricted hr hn v

/-- Two explicit counts on opposite sides of the transition in the
    equality question about five-element sets. -/
theorem five_counts :
    (restrictedLayer 22 5 13776).card = 170544 ∧
    (restrictedLayer 23 5 16781).card = 82372752 := by
  constructor
  · have a := count_restricted (by decide : 3 ≤ 5) (by decide : 4*5 ≤ 22)
      (restricted5 22 (by decide))
    rw [show expected 22 5 = 13776 by decide +kernel,
        show population 22 5 = 170544 by decide +kernel] at a
    exact a
  · have a := count_restricted (by decide : 3 ≤ 5) (by decide : 4*5 ≤ 23)
      (restricted5 23 (by decide))
    rw [show expected 23 5 = 16781 by decide +kernel,
        show population 23 5 = 82372752 by decide +kernel] at a
    exact a

theorem twenty_six_count (v : Restricted 26 6) :
    (restrictedLayer 26 6 123096).card = 787386600 := by
  have a := count_restricted (by decide : 3 ≤ 6) (by decide : 4*6 ≤ 26) v
  rw [show expected 26 6 = 123096 by decide +kernel,
      show population 26 6 = 787386600 by decide +kernel] at a
  exact a

theorem sixteen_count :
    (restrictedLayer 16 3 230).card = 524160 := by
  have a := count_restricted (by decide : 3 ≤ 3) (by decide : 4*3 ≤ 16)
    (restricted3 16 (by decide))
  rw [show expected 16 3 = 230 by decide +kernel,
      show population 16 3 = 524160 by decide +kernel] at a
  exact a

#print axioms number_at_maximum
#print axioms five_counts
#print axioms twenty_six_count
#print axioms sixteen_count

end Four
