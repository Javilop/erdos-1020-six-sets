import CuatroResultados
import Tipos6

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



theorem restricted6 (n : ℕ) (hn : 24 ≤ n) : Restricted n 6 :=
  restricted_of (by decide) hn (nontrivial6 n hn) (classification6 n hn)

theorem best6 : BestDistance 6 :=
  optimal_of (by decide) (by decide) sharp_distance6 at25.2

#print axioms restricted6
#print axioms best6
end Four
