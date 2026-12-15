import LinkLowSumPart0
import LinkLowSumPart1
import LinkLowSumPart2
import LinkLowSumPart3
import LinkLowSumPart4
import LinkLowSumPart5
import LinkLowSumPart6
import LinkLowSumPart7
import LinkLowWalk1
import LinkLowWalk2
import LinkLowWalk3
import LinkLowWalk4
import LinkLowWalk5
import LinkLowWalk6
import LinkLowWalk7
import LinkLowWalk8
import LinkLowWalk9
import LinkLowWalk10
import LinkLowWalk11
import LinkLowWalk12
import LinkLowWalk13
import LinkLowWalk14
import LinkLowWalk15
import LinkLowWalk16
import LinkLowWalk17
import LinkLowWalk18
import LinkLowWalk19
import LinkLowWalk20
import LinkLowWalk21
import LinkLowWalk22
import LinkLowWalk23
import LinkLowWalk24
import LinkLowWalk25

namespace Four.Projected
namespace LinkLow
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option Elab.async false
set_option exponentiation.threshold 16384
lemma last : concluded 29 6 374235785315235374446482790512896015535711629348929 1000000000 220650 sLast = true := by
  apply lastReport (attach (attach (attach region0 region1) (attach region2 region3)) (attach (attach region4 region5) (attach region6 region7)))
  decide +kernel
theorem solve {F : Family 29} (G : Game F 6) (u12705 : face 29 2280499316764715563033254504687883965250754895413248 ∈ F) (v12103 : face 29 2280499316764715563033253227448237003866714621083648 ∉ F)
    : F.card ≤ 220650 := by
  have h0 := beginProof F master
  have h1 := walk1 G h0
  have h2 := walk2 G h1
  have h3 := walk3 G h2
  have h4 := walk4 G h3
  have h5 := walk5 G h4
  have h6 := walk6 G h5
  have h7 := walk7 G h6
  have h8 := walk8 G h7
  have h9 := walk9 G h8
  have h10 := walk10 G h9
  have h11 := walk11 G h10
  have h12 := walk12 G h11
  have h13 := walk13 G h12
  have h14 := walk14 G h13
  have h15 := walk15 G h14
  have h16 := walk16 G h15
  have h17 := walk17 G h16
  have h18 := walk18 G h17
  have h19 := walk19 G h18
  have h20 := walk20 G h19
  have h21 := walk21 G h20
  have h22 := walk22 G h21
  have h23 := walk23 G h22
  have h24 := walk24 G h23
  have h25 := walk25 G h24
  have h26 := h25.present (i:=7103) (h:=24142647436368) u12705 (by rfl) (by decide +kernel)
  have h27 := h26.absent (i:=11823) (h:=79898000041322) v12103 (by rfl)
  have v := last
  rw [← receipt] at v
  exact below G h27 (by decide) v

#print axioms solve
end LinkLow
end Four.Projected
