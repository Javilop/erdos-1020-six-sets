import LinkHighSumPart0
import LinkHighSumPart1
import LinkHighSumPart2
import LinkHighSumPart3
import LinkHighSumPart4
import LinkHighSumPart5
import LinkHighSumPart6
import LinkHighSumPart7
import LinkHighWalk1
import LinkHighWalk2
import LinkHighWalk3
import LinkHighWalk4
import LinkHighWalk5
import LinkHighWalk6
import LinkHighWalk7
import LinkHighWalk8
import LinkHighWalk9
import LinkHighWalk10
import LinkHighWalk11
import LinkHighWalk12
import LinkHighWalk13
import LinkHighWalk14
import LinkHighWalk15
import LinkHighWalk16
import LinkHighWalk17
import LinkHighWalk18
import LinkHighWalk19
import LinkHighWalk20
import LinkHighWalk21
import LinkHighWalk22
import LinkHighWalk23
import LinkHighWalk24
import LinkHighWalk25
import LinkHighWalk26
import LinkHighWalk27
import LinkHighWalk28
import LinkHighWalk29
import LinkHighWalk30
import LinkHighWalk31
import LinkHighWalk32

namespace Four.Projected
namespace LinkHigh
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option Elab.async false
set_option exponentiation.threshold 16384
lemma last : concluded 29 6 374235785315235374446482790512896015535711629348929 1000000000 220650 sLast = true := by
  apply lastReport (attach (attach (attach region0 region1) (attach region2 region3)) (attach (attach region4 region5) (attach region6 region7)))
  decide +kernel
theorem solve {F : Family 29} (G : Game F 6) (u12103 : face 29 2280499316764715563033253227448237003866714621083648 ∈ F)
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
  have h26 := walk26 G h25
  have h27 := walk27 G h26
  have h28 := walk28 G h27
  have h29 := walk29 G h28
  have h30 := walk30 G h29
  have h31 := walk31 G h30
  have h32 := walk32 G h31
  have h33 := h32.present (i:=11823) (h:=38527136801109) u12103 (by rfl) (by decide +kernel)
  have v := last
  rw [← receipt] at v
  exact below G h33 (by decide) v

#print axioms solve
end LinkHigh
end Four.Projected
