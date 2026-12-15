import Recibos7

namespace Four.LP.Blocks.Partition7
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem first : starts widths 7 firstRow = true := by decide +kernel

end Four.LP.Blocks.Partition7
