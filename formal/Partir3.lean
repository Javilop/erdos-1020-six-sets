import Ejecutar

open Finset Erdos1020Proof
namespace Four.LP.Blocks.Partition3
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def widths : List ℕ := [4,4,3]
def firstRow : Balance := ⟨(.fork (.fork (.fork (.line [3,0,0] 0)
    (.line [2,1,0] 0))
    (.fork (.line [1,2,0] 0)
    (.fork (.line [0,3,0] 0)
    (.line [2,0,1] 0))))
    (.fork (.fork (.line [1,1,1] 0)
    (.line [0,2,1] 0))
    (.fork (.line [1,0,2] 0)
    (.fork (.line [0,1,2] 0)
    (.line [0,0,3] 0))))),
  (.fork (.fork (.line [2,0,0] 0)
    (.fork (.line [1,1,0] 0)
    (.line [0,2,0] 0)))
    (.fork (.line [1,0,1] 0)
    (.fork (.line [0,1,1] 0)
    (.line [0,0,2] 0))))⟩

def pack0 : List Ticket := [
  ⟨0,5,3,6,174⟩,
  ⟨4,1,3,6,492⟩,
  ⟨14,1,1,6,6⟩,
  ⟨4,6,3,1,174⟩,
  ⟨4,1,5,1,924⟩,
  ⟨2,1,1,1,246⟩,
  ⟨2,14,1,3,1344⟩,
  ⟨0,6,1,7,126⟩,
  ⟨4,2,1,7,210⟩]

def program : List Ticket := pack0

theorem upper {x : Edge 12 → ℝ} (G : PartitionTests x 3)
    {i : Fin 12} (hi : i.val+1 = 12) :
    (112:ℝ)*escaped x i 3 ≤ (75:ℝ)*holes x i 3 := by
  have t := certificate (by decide : 0 < 3) (by decide : 4*3 = 12) G hi
    (p:=75) (q:=112) (w:=widths) firstRow program rfl
    (by decide +kernel) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at t
  exact t

#print axioms Four.LP.Blocks.Partition3.upper

end Four.LP.Blocks.Partition3
