import CuatroResultados
import Tipos5

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



theorem restricted5 (n : ℕ) (hn : 20 ≤ n) : Restricted n 5 :=
  restricted_of (by decide) hn (nontrivial5 n hn) (classification5 n hn)

theorem best5 : BestDistance 5 :=
  optimal_of (by decide) (by decide) sharp_distance5 at21.2

#print axioms restricted5
#print axioms best5
end Four
