import Ejecutar

open Finset Erdos1020Proof
namespace Four.LP.Blocks.Partition4
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def widths : List ℕ := [4,4,4,3]
def firstRow : Balance := ⟨(.fork (.fork (.fork (.fork (.fork (.line [4,0,0,0] 0)
    (.line [3,1,0,0] 0))
    (.fork (.line [2,2,0,0] 0)
    (.line [1,3,0,0] 0)))
    (.fork (.fork (.line [0,4,0,0] 0)
    (.line [3,0,1,0] 0))
    (.fork (.line [2,1,1,0] 0)
    (.line [1,2,1,0] 0))))
    (.fork (.fork (.fork (.line [0,3,1,0] 0)
    (.line [2,0,2,0] 0))
    (.fork (.line [1,1,2,0] 0)
    (.line [0,2,2,0] 0)))
    (.fork (.fork (.line [1,0,3,0] 0)
    (.line [0,1,3,0] 0))
    (.fork (.line [0,0,4,0] 0)
    (.fork (.line [3,0,0,1] 0)
    (.line [2,1,0,1] 0))))))
    (.fork (.fork (.fork (.fork (.line [1,2,0,1] 0)
    (.line [0,3,0,1] 0))
    (.fork (.line [2,0,1,1] 0)
    (.line [1,1,1,1] 0)))
    (.fork (.fork (.line [0,2,1,1] 0)
    (.line [1,0,2,1] 0))
    (.fork (.line [0,1,2,1] 0)
    (.line [0,0,3,1] 0))))
    (.fork (.fork (.fork (.line [2,0,0,2] 0)
    (.line [1,1,0,2] 0))
    (.fork (.line [0,2,0,2] 0)
    (.line [1,0,1,2] 0)))
    (.fork (.fork (.line [0,1,1,2] 0)
    (.line [0,0,2,2] 0))
    (.fork (.line [1,0,0,3] 0)
    (.fork (.line [0,1,0,3] 0)
    (.line [0,0,1,3] 0))))))),
  (.fork (.fork (.fork (.fork (.line [3,0,0,0] 0)
    (.line [2,1,0,0] 0))
    (.fork (.line [1,2,0,0] 0)
    (.fork (.line [0,3,0,0] 0)
    (.line [2,0,1,0] 0))))
    (.fork (.fork (.line [1,1,1,0] 0)
    (.line [0,2,1,0] 0))
    (.fork (.line [1,0,2,0] 0)
    (.fork (.line [0,1,2,0] 0)
    (.line [0,0,3,0] 0)))))
    (.fork (.fork (.fork (.line [2,0,0,1] 0)
    (.line [1,1,0,1] 0))
    (.fork (.line [0,2,0,1] 0)
    (.fork (.line [1,0,1,1] 0)
    (.line [0,1,1,1] 0))))
    (.fork (.fork (.line [0,0,2,1] 0)
    (.line [1,0,0,2] 0))
    (.fork (.line [0,1,0,2] 0)
    (.fork (.line [0,0,1,2] 0)
    (.line [0,0,0,3] 0))))))⟩

def pack0 : List Ticket := [
  ⟨10,21,3,12,96⟩,
  ⟨20,21,11,10,117⟩,
  ⟨12,10,15,10,72⟩,
  ⟨28,9,27,10,387⟩,
  ⟨12,5,19,6,336⟩,
  ⟨62,25,5,6,11⟩,
  ⟨1,1,21,6,229⟩,
  ⟨62,25,25,14,576⟩,
  ⟨12,1,19,30,96⟩,
  ⟨10,26,19,1,432⟩,
  ⟨12,25,13,9,617⟩,
  ⟨12,5,21,9,250⟩,
  ⟨28,25,21,9,184⟩,
  ⟨10,62,13,9,101⟩,
  ⟨16,22,27,5,72⟩,
  ⟨18,62,13,5,144⟩,
  ⟨22,30,25,5,216⟩,
  ⟨4,18,27,13,18⟩,
  ⟨12,2,27,13,171⟩,
  ⟨12,10,11,13,45⟩,
  ⟨28,62,13,13,254⟩,
  ⟨28,9,5,13,240⟩,
  ⟨18,17,25,13,198⟩,
  ⟨10,1,25,13,226⟩,
  ⟨16,26,27,29,216⟩,
  ⟨8,25,21,29,420⟩,
  ⟨10,1,9,29,516⟩,
  ⟨24,10,3,3,228⟩,
  ⟨28,62,25,3,204⟩,
  ⟨28,18,5,11,288⟩,
  ⟨0,14,17,7,18⟩,
  ⟨8,6,25,7,228⟩,
  ⟨24,6,9,7,36⟩,
  ⟨10,10,62,7,6⟩,
  ⟨20,28,5,15,171⟩]

def pack1 : List Ticket := [
  ⟨12,2,9,15,117⟩,
  ⟨24,12,6,31,24⟩]

def program : List Ticket := pack0 ++ pack1

theorem upper {x : Edge 16 → ℝ} (G : PartitionTests x 4)
    {i : Fin 16} (hi : i.val+1 = 16) :
    (24:ℝ)*escaped x i 4 ≤ (18:ℝ)*holes x i 4 := by
  have t := certificate (by decide : 0 < 4) (by decide : 4*4 = 16) G hi
    (p:=18) (q:=24) (w:=widths) firstRow program rfl
    (by decide +kernel) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at t
  exact t

#print axioms Four.LP.Blocks.Partition4.upper

end Four.LP.Blocks.Partition4
