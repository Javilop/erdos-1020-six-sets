import Ejecutar

open Finset Erdos1020Proof
namespace Four.LP.Blocks.Partition2
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def widths : List ℕ := [4,3]
def firstRow : Balance := ⟨(.fork (.line [2,0] 0)
    (.fork (.line [1,1] 0)
    (.line [0,2] 0))),
  (.fork (.line [1,0] 0)
    (.line [0,1] 0))⟩

def pack0 : List Ticket := [
  ⟨0,1,1,1,6⟩]

def program : List Ticket := pack0

theorem upper {x : Edge 8 → ℝ} (G : PartitionTests x 2)
    {i : Fin 8} (hi : i.val+1 = 8) :
    (2:ℝ)*escaped x i 2 ≤ (1:ℝ)*holes x i 2 := by
  have t := certificate (by decide : 0 < 2) (by decide : 4*2 = 8) G hi
    (p:=1) (q:=2) (w:=widths) firstRow program rfl
    (by decide +kernel) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at t
  exact t

#print axioms Four.LP.Blocks.Partition2.upper

end Four.LP.Blocks.Partition2
