import GridPart0
import GridPart1
import GridPart2
import GridPart3
import GridPart4
import GridPart5
import GridPart6
import GridPart7
import GridPart8
import GridPart9
import GridPart10
import GridPart11
import GridPart12
import GridPart13
import GridPart14
import GridPart15
import GridPart16
import GridPart17
import GridPart18
import GridPart19
import GridPart20
import GridPart21
import GridPart22
import GridPart23
import GridPart24
import GridPart25
import GridPart26
import GridPart27
import GridPart28
import GridPart29
import GridPart30
import GridPart31

namespace Four.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option Elab.async false
set_option exponentiation.threshold 16384
def start : State := ⟨(.fork (.fork (.fork (.fork (.fork zero0 zero1) (.fork zero2 zero3)) (.fork (.fork zero4 zero5) (.fork zero6 zero7))) (.fork (.fork (.fork zero8 zero9) (.fork zero10 zero11)) (.fork (.fork zero12 zero13) (.fork zero14 zero15)))) (.fork (.fork (.fork (.fork zero16 zero17) (.fork zero18 zero19)) (.fork (.fork zero20 zero21) (.fork zero22 zero23))) (.fork (.fork (.fork zero24 zero25) (.fork zero26 zero27)) (.fork (.fork zero28 zero29) (.fork zero30 zero31))))),0⟩
lemma master : beforeRun 29 7 380083219112251692079178588129730597109471742267457 start = true := (readyPair (readyPair (readyPair (readyPair (readyPair hzero0 hzero1) (readyPair hzero2 hzero3)) (readyPair (readyPair hzero4 hzero5) (readyPair hzero6 hzero7))) (readyPair (readyPair (readyPair hzero8 hzero9) (readyPair hzero10 hzero11)) (readyPair (readyPair hzero12 hzero13) (readyPair hzero14 hzero15)))) (readyPair (readyPair (readyPair (readyPair hzero16 hzero17) (readyPair hzero18 hzero19)) (readyPair (readyPair hzero20 hzero21) (readyPair hzero22 hzero23))) (readyPair (readyPair (readyPair hzero24 hzero25) (readyPair hzero26 hzero27)) (readyPair (readyPair hzero28 hzero29) (readyPair hzero30 hzero31)))))
#print axioms master
end Four.Grid
