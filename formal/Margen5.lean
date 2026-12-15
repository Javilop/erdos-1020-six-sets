import BasesMargen
import Caso5
namespace Four
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option Elab.async false
set_option exponentiation.threshold 16384

lemma mc5_0_41 : Sheet.adjusted 21 sh5_0_41 = 0 := by rfl
lemma mc5_133_41 : Sheet.adjusted 21 sh5_133_41 = 0 := by rfl
lemma mc5_266_41 : Sheet.adjusted 21 sh5_266_41 = 0 := by rfl
lemma mc5_399_41 : Sheet.adjusted 21 sh5_399_41 = 0 := by rfl
lemma mc5_532_41 : Sheet.adjusted 21 sh5_532_41 = 0 := by rfl
lemma mc5_665_41 : Sheet.adjusted 21 sh5_665_41 = 0 := by rfl
lemma mc5_798_41 : Sheet.adjusted 21 sh5_798_41 = 0 := by rfl
lemma mc5_931_41 : Sheet.adjusted 21 sh5_931_41 = 1696608102 := by rfl
lemma mc5_1064_41 : Sheet.adjusted 21 sh5_1064_41 = 1895967674 := by rfl
lemma mc5_1197_41 : Sheet.adjusted 21 sh5_1197_41 = 0 := by rfl
lemma mc5_1330_41 : Sheet.adjusted 21 sh5_1330_41 = 0 := by rfl
lemma mc5_1463_41 : Sheet.adjusted 21 sh5_1463_41 = 0 := by rfl
lemma mc5_1596_41 : Sheet.adjusted 21 sh5_1596_41 = 0 := by rfl
lemma mc5_1729_41 : Sheet.adjusted 21 sh5_1729_41 = 0 := by rfl
lemma mc5_1862_41 : Sheet.adjusted 21 sh5_1862_41 = 329916931 := by rfl
lemma mc5_1995_41 : Sheet.adjusted 21 sh5_1995_41 = 215422277 := by rfl
lemma mc5_2128_41 : Sheet.adjusted 21 sh5_2128_41 = 0 := by rfl
lemma mc5_2261_41 : Sheet.adjusted 21 sh5_2261_41 = 0 := by rfl
lemma mc5_2394_41 : Sheet.adjusted 21 sh5_2394_41 = 0 := by rfl
lemma mc5_2527_41 : Sheet.adjusted 21 sh5_2527_41 = 4547107738 := by rfl
lemma mc5_2660_41 : Sheet.adjusted 21 sh5_2660_41 = 10223020141 := by rfl
lemma mc5_2793_41 : Sheet.adjusted 21 sh5_2793_41 = 0 := by rfl
lemma mc5_2926_41 : Sheet.adjusted 21 sh5_2926_41 = 2489332355 := by rfl
lemma mc5_3059_41 : Sheet.adjusted 21 sh5_3059_41 = 12005266106 := by rfl
lemma mc5_3192_41 : Sheet.adjusted 21 sh5_3192_41 = 10627192238 := by rfl
lemma mc5_3325_41 : Sheet.adjusted 21 sh5_3325_41 = 0 := by rfl
lemma mc5_3458_41 : Sheet.adjusted 21 sh5_3458_41 = 23498455708 := by rfl
lemma mc5_3591_41 : Sheet.adjusted 21 sh5_3591_41 = 38514813798 := by rfl
lemma mc5_3724_41 : Sheet.adjusted 21 sh5_3724_41 = 20881230525 := by rfl
lemma mc5_3857_39 : Sheet.adjusted 21 sh5_3857_39 = 48691805912 := by rfl
lemma mc5_3990_40 : Sheet.adjusted 21 sh5_3990_40 = 47270269692 := by rfl
lemma mc5_4123_40 : Sheet.adjusted 21 sh5_4123_40 = 37920324404 := by rfl
lemma stable_base5 : Stable 21 5 := by
  intro F G
  have h0 := beginProof F st5
  have h1 := runQuick_sound (by decide) (by decide) G h0 b5_1 step5_1
  have h2 := runQuick_sound (by decide) (by decide) G h1 b5_2 step5_2
  have h3 := runQuick_sound (by decide) (by decide) G h2 b5_3 step5_3
  have h4 := runQuick_sound (by decide) (by decide) G h3 b5_4 step5_4
  have h5 := runQuick_sound (by decide) (by decide) G h4 b5_5 step5_5
  have h6 := runQuick_sound (by decide) (by decide) G h5 b5_6 step5_6
  have h7 := runQuick_sound (by decide) (by decide) G h6 b5_7 step5_7
  have h8 := runQuick_sound (by decide) (by decide) G h7 b5_8 step5_8
  have h9 := runQuick_sound (by decide) (by decide) G h8 b5_9 step5_9
  have h10 := runQuick_sound (by decide) (by decide) G h9 b5_10 step5_10
  have h11 := runQuick_sound (by decide) (by decide) G h10 b5_11 step5_11
  have h12 := runQuick_sound (by decide) (by decide) G h11 b5_12 step5_12
  have h13 := runQuick_sound (by decide) (by decide) G h12 b5_13 step5_13
  have h14 := runQuick_sound (by decide) (by decide) G h13 b5_14 step5_14
  have h15 := runQuick_sound (by decide) (by decide) G h14 b5_15 step5_15
  have h16 := runQuick_sound (by decide) (by decide) G h15 b5_16 step5_16
  have h17 := runQuick_sound (by decide) (by decide) G h16 b5_17 step5_17
  have h18 := runQuick_sound (by decide) (by decide) G h17 b5_18 step5_18
  have h19 := runQuick_sound (by decide) (by decide) G h18 b5_19 step5_19
  have h20 := runQuick_sound (by decide) (by decide) G h19 b5_20 step5_20
  have h21 := runQuick_sound (by decide) (by decide) G h20 b5_21 step5_21
  have h22 := runQuick_sound (by decide) (by decide) G h21 b5_22 step5_22
  have h23 := runQuick_sound (by decide) (by decide) G h22 b5_23 step5_23
  have h24 := runQuick_sound (by decide) (by decide) G h23 b5_24 step5_24
  have h25 := runQuick_sound (by decide) (by decide) G h24 b5_25 step5_25
  have h26 := runQuick_sound (by decide) (by decide) G h25 b5_26 step5_26
  have h27 := runQuick_sound (by decide) (by decide) G h26 b5_27 step5_27
  have h28 := runQuick_sound (by decide) (by decide) G h27 b5_28 step5_28
  have h29 := runQuick_sound (by decide) (by decide) G h28 b5_29 step5_29
  have h30 := runQuick_sound (by decide) (by decide) G h29 b5_30 step5_30
  have h31 := runQuick_sound (by decide) (by decide) G h30 b5_31 step5_31
  have h32 := runQuick_sound (by decide) (by decide) G h31 b5_32 step5_32
  have h33 := runQuick_sound (by decide) (by decide) G h32 b5_33 step5_33
  have h34 := runQuick_sound (by decide) (by decide) G h33 b5_34 step5_34
  have h35 := runQuick_sound (by decide) (by decide) G h34 b5_35 step5_35
  have h36 := runQuick_sound (by decide) (by decide) G h35 b5_36 step5_36
  have h37 := runQuick_sound (by decide) (by decide) G h36 b5_37 step5_37
  have h38 := runQuick_sound (by decide) (by decide) G h37 b5_38 step5_38
  have h39 := runQuick_sound (by decide) (by decide) G h38 b5_39 step5_39
  have h40 := runQuick_sound (by decide) (by decide) G h39 b5_40 step5_40
  have h41 := runQuick_sound (by decide) (by decide) G h40 b5_41 step5_41
  apply exactMargin (by decide) G h41
  apply closeMargin last5 (combineMargin (combineMargin (combineMargin (combineMargin (combineMargin mc5_0_41 mc5_133_41) (combineMargin mc5_266_41 mc5_399_41)) (combineMargin (combineMargin mc5_532_41 mc5_665_41) (combineMargin mc5_798_41 mc5_931_41))) (combineMargin (combineMargin (combineMargin mc5_1064_41 mc5_1197_41) (combineMargin mc5_1330_41 mc5_1463_41)) (combineMargin (combineMargin mc5_1596_41 mc5_1729_41) (combineMargin mc5_1862_41 mc5_1995_41)))) (combineMargin (combineMargin (combineMargin (combineMargin mc5_2128_41 mc5_2261_41) (combineMargin mc5_2394_41 mc5_2527_41)) (combineMargin (combineMargin mc5_2660_41 mc5_2793_41) (combineMargin mc5_2926_41 mc5_3059_41))) (combineMargin (combineMargin (combineMargin mc5_3192_41 mc5_3325_41) (combineMargin mc5_3458_41 mc5_3591_41)) (combineMargin (combineMargin mc5_3724_41 mc5_3857_39) (combineMargin mc5_3990_40 mc5_4123_40)))))
  decide +kernel

lemma stable5 : ∀ n ≥ 21, Stable n 5 :=
  spread (by decide) (by decide) (by decide) stable_base5 (fun n hn => stable4 n (by omega))

#print axioms stable5
end Four
