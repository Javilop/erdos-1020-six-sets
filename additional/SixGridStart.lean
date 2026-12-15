import SixGridPart0
import SixGridPart1
import SixGridPart2
import SixGridPart3
import SixGridPart4
import SixGridPart5
import SixGridPart6
import SixGridPart7

namespace Four.Projected
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option Elab.async false
set_option exponentiation.threshold 16384
def start : State := ⟨(.fork (.fork (.fork zero0 zero1) (.fork zero2 zero3)) (.fork (.fork zero4 zero5) (.fork zero6 zero7))),0⟩
lemma master : beforeRun 29 6 374235785315235374446482790512896015535711629348929 start = true := (readyPair (readyPair (readyPair hzero0 hzero1) (readyPair hzero2 hzero3)) (readyPair (readyPair hzero4 hzero5) (readyPair hzero6 hzero7)))
#print axioms master
end Four.Projected
