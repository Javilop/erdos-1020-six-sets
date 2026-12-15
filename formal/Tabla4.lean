import CuatroResultados
import Tipos4

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



theorem restricted4 (n : ℕ) (hn : 16 ≤ n) : Restricted n 4 :=
  restricted_of (by decide) hn (nontrivial4 n hn) (classification4 n hn)

theorem best4 : BestDistance 4 :=
  optimal_of (by decide) (by decide) sharp_distance4 at17.2

#print axioms restricted4
#print axioms best4
end Four
