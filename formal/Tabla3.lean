import CuatroResultados
import Tipos3

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}



theorem restricted3 (n : ℕ) (hn : 12 ≤ n) : Restricted n 3 :=
  restricted_of (by decide) hn (nontrivial3 n hn) (classification3 n hn)

theorem best3 : BestDistance 3 :=
  optimal_of (by decide) (by decide) sharp_distance3 at13.2

#print axioms restricted3
#print axioms best3
end Four
