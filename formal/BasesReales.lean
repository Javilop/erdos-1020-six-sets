import CosteReal
import Cierre

open Finset Erdos1020Proof
namespace Four
variable {n k r : ℕ}


namespace LP
variable {x : Edge n → ℝ} {m : ℕ} {a b c d : Draw} {p q : Cell} {S : Sheet}

set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option Elab.async false
set_option exponentiation.threshold 16384

lemma stable_base2 : StableReal 13 2 :=
  compact (by decide) (m:=4797324681010433232961) (a:=init2) (rows:=cyclic) (by decide +kernel)

lemma stable_base3 : StableReal 13 3 :=
  compact (by decide) (m:=4797324676611312717889) (a:=init3) (rows:=batch3) (by decide +kernel)

lemma stable_base4 : StableReal 17 4 := by
  intro F G
  have h0 := start F st4
  have h1 := runRows_sound G h0 b4_1 step4_1
  have h2 := runRows_sound G h1 b4_2 step4_2
  have h3 := runRows_sound G h2 b4_3 step4_3
  have h4 := runRows_sound G h3 b4_4 step4_4
  have h5 := runRows_sound G h4 b4_5 step4_5
  have h6 := runRows_sound G h5 b4_6 step4_6
  have h7 := runRows_sound G h6 b4_7 step4_7
  have h8 := runRows_sound G h7 b4_8 step4_8
  exact final (by decide) G h8 (by decide +kernel)

lemma stable_base5 : StableReal 21 5 := by
  intro F G
  have h0 := start F st5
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
  apply final (by decide) G h41
  apply closeMargin last5 (combineMargin (combineMargin (combineMargin (combineMargin (combineMargin mc5_0_41 mc5_133_41) (combineMargin mc5_266_41 mc5_399_41)) (combineMargin (combineMargin mc5_532_41 mc5_665_41) (combineMargin mc5_798_41 mc5_931_41))) (combineMargin (combineMargin (combineMargin mc5_1064_41 mc5_1197_41) (combineMargin mc5_1330_41 mc5_1463_41)) (combineMargin (combineMargin mc5_1596_41 mc5_1729_41) (combineMargin mc5_1862_41 mc5_1995_41)))) (combineMargin (combineMargin (combineMargin (combineMargin mc5_2128_41 mc5_2261_41) (combineMargin mc5_2394_41 mc5_2527_41)) (combineMargin (combineMargin mc5_2660_41 mc5_2793_41) (combineMargin mc5_2926_41 mc5_3059_41))) (combineMargin (combineMargin (combineMargin mc5_3192_41 mc5_3325_41) (combineMargin mc5_3458_41 mc5_3591_41)) (combineMargin (combineMargin mc5_3724_41 mc5_3857_39) (combineMargin mc5_3990_40 mc5_4123_40)))))
  decide +kernel

lemma stable_base6 : StableReal 25 6 := by
  intro F G
  have h0 := start F st6
  have h1 := runQuick_sound (by decide) (by decide) G h0 b6_1 step6_1
  have h2 := runQuick_sound (by decide) (by decide) G h1 b6_2 step6_2
  have h3 := runQuick_sound (by decide) (by decide) G h2 b6_3 step6_3
  have h4 := runQuick_sound (by decide) (by decide) G h3 b6_4 step6_4
  have h5 := runQuick_sound (by decide) (by decide) G h4 b6_5 step6_5
  have h6 := runQuick_sound (by decide) (by decide) G h5 b6_6 step6_6
  have h7 := runQuick_sound (by decide) (by decide) G h6 b6_7 step6_7
  have h8 := runQuick_sound (by decide) (by decide) G h7 b6_8 step6_8
  have h9 := runQuick_sound (by decide) (by decide) G h8 b6_9 step6_9
  have h10 := runQuick_sound (by decide) (by decide) G h9 b6_10 step6_10
  have h11 := runQuick_sound (by decide) (by decide) G h10 b6_11 step6_11
  have h12 := runQuick_sound (by decide) (by decide) G h11 b6_12 step6_12
  have h13 := runQuick_sound (by decide) (by decide) G h12 b6_13 step6_13
  have h14 := runQuick_sound (by decide) (by decide) G h13 b6_14 step6_14
  have h15 := runQuick_sound (by decide) (by decide) G h14 b6_15 step6_15
  have h16 := runQuick_sound (by decide) (by decide) G h15 b6_16 step6_16
  have h17 := runQuick_sound (by decide) (by decide) G h16 b6_17 step6_17
  have h18 := runQuick_sound (by decide) (by decide) G h17 b6_18 step6_18
  have h19 := runQuick_sound (by decide) (by decide) G h18 b6_19 step6_19
  have h20 := runQuick_sound (by decide) (by decide) G h19 b6_20 step6_20
  have h21 := runQuick_sound (by decide) (by decide) G h20 b6_21 step6_21
  have h22 := runQuick_sound (by decide) (by decide) G h21 b6_22 step6_22
  have h23 := runQuick_sound (by decide) (by decide) G h22 b6_23 step6_23
  have h24 := runQuick_sound (by decide) (by decide) G h23 b6_24 step6_24
  have h25 := runQuick_sound (by decide) (by decide) G h24 b6_25 step6_25
  have h26 := runQuick_sound (by decide) (by decide) G h25 b6_26 step6_26
  have h27 := runQuick_sound (by decide) (by decide) G h26 b6_27 step6_27
  have h28 := runQuick_sound (by decide) (by decide) G h27 b6_28 step6_28
  have h29 := runQuick_sound (by decide) (by decide) G h28 b6_29 step6_29
  have h30 := runQuick_sound (by decide) (by decide) G h29 b6_30 step6_30
  have h31 := runQuick_sound (by decide) (by decide) G h30 b6_31 step6_31
  have h32 := runQuick_sound (by decide) (by decide) G h31 b6_32 step6_32
  have h33 := runQuick_sound (by decide) (by decide) G h32 b6_33 step6_33
  have h34 := runQuick_sound (by decide) (by decide) G h33 b6_34 step6_34
  have h35 := runQuick_sound (by decide) (by decide) G h34 b6_35 step6_35
  have h36 := runQuick_sound (by decide) (by decide) G h35 b6_36 step6_36
  have h37 := runQuick_sound (by decide) (by decide) G h36 b6_37 step6_37
  have h38 := runQuick_sound (by decide) (by decide) G h37 b6_38 step6_38
  have h39 := runQuick_sound (by decide) (by decide) G h38 b6_39 step6_39
  have h40 := runQuick_sound (by decide) (by decide) G h39 b6_40 step6_40
  have h41 := runQuick_sound (by decide) (by decide) G h40 b6_41 step6_41
  have h42 := runQuick_sound (by decide) (by decide) G h41 b6_42 step6_42
  have h43 := runQuick_sound (by decide) (by decide) G h42 b6_43 step6_43
  have h44 := runQuick_sound (by decide) (by decide) G h43 b6_44 step6_44
  have h45 := runQuick_sound (by decide) (by decide) G h44 b6_45 step6_45
  have h46 := runQuick_sound (by decide) (by decide) G h45 b6_46 step6_46
  have h47 := runQuick_sound (by decide) (by decide) G h46 b6_47 step6_47
  have h48 := runQuick_sound (by decide) (by decide) G h47 b6_48 step6_48
  have h49 := runQuick_sound (by decide) (by decide) G h48 b6_49 step6_49
  have h50 := runQuick_sound (by decide) (by decide) G h49 b6_50 step6_50
  have h51 := runQuick_sound (by decide) (by decide) G h50 b6_51 step6_51
  have h52 := runQuick_sound (by decide) (by decide) G h51 b6_52 step6_52
  have h53 := runQuick_sound (by decide) (by decide) G h52 b6_53 step6_53
  have h54 := runQuick_sound (by decide) (by decide) G h53 b6_54 step6_54
  have h55 := runQuick_sound (by decide) (by decide) G h54 b6_55 step6_55
  have h56 := runQuick_sound (by decide) (by decide) G h55 b6_56 step6_56
  have h57 := runQuick_sound (by decide) (by decide) G h56 b6_57 step6_57
  have h58 := runQuick_sound (by decide) (by decide) G h57 b6_58 step6_58
  have h59 := runQuick_sound (by decide) (by decide) G h58 b6_59 step6_59
  have h60 := runQuick_sound (by decide) (by decide) G h59 b6_60 step6_60
  have h61 := runQuick_sound (by decide) (by decide) G h60 b6_61 step6_61
  have h62 := runQuick_sound (by decide) (by decide) G h61 b6_62 step6_62
  have h63 := runQuick_sound (by decide) (by decide) G h62 b6_63 step6_63
  have h64 := runQuick_sound (by decide) (by decide) G h63 b6_64 step6_64
  have h65 := runQuick_sound (by decide) (by decide) G h64 b6_65 step6_65
  have h66 := runQuick_sound (by decide) (by decide) G h65 b6_66 step6_66
  have h67 := runQuick_sound (by decide) (by decide) G h66 b6_67 step6_67
  have h68 := runQuick_sound (by decide) (by decide) G h67 b6_68 step6_68
  have h69 := runQuick_sound (by decide) (by decide) G h68 b6_69 step6_69
  have h70 := runQuick_sound (by decide) (by decide) G h69 b6_70 step6_70
  have h71 := runQuick_sound (by decide) (by decide) G h70 b6_71 step6_71
  have h72 := runQuick_sound (by decide) (by decide) G h71 b6_72 step6_72
  have h73 := runQuick_sound (by decide) (by decide) G h72 b6_73 step6_73
  have h74 := runQuick_sound (by decide) (by decide) G h73 b6_74 step6_74
  have h75 := runQuick_sound (by decide) (by decide) G h74 b6_75 step6_75
  have h76 := runQuick_sound (by decide) (by decide) G h75 b6_76 step6_76
  have h77 := runQuick_sound (by decide) (by decide) G h76 b6_77 step6_77
  have h78 := runQuick_sound (by decide) (by decide) G h77 b6_78 step6_78
  have h79 := runQuick_sound (by decide) (by decide) G h78 b6_79 step6_79
  have h80 := runQuick_sound (by decide) (by decide) G h79 b6_80 step6_80
  have h81 := runQuick_sound (by decide) (by decide) G h80 b6_81 step6_81
  have h82 := runQuick_sound (by decide) (by decide) G h81 b6_82 step6_82
  have h83 := runQuick_sound (by decide) (by decide) G h82 b6_83 step6_83
  have h84 := runQuick_sound (by decide) (by decide) G h83 b6_84 step6_84
  have h85 := runQuick_sound (by decide) (by decide) G h84 b6_85 step6_85
  have h86 := runQuick_sound (by decide) (by decide) G h85 b6_86 step6_86
  have h87 := runQuick_sound (by decide) (by decide) G h86 b6_87 step6_87
  have h88 := runQuick_sound (by decide) (by decide) G h87 b6_88 step6_88
  have h89 := runQuick_sound (by decide) (by decide) G h88 b6_89 step6_89
  have h90 := runQuick_sound (by decide) (by decide) G h89 b6_90 step6_90
  have h91 := runQuick_sound (by decide) (by decide) G h90 b6_91 step6_91
  have h92 := runQuick_sound (by decide) (by decide) G h91 b6_92 step6_92
  have h93 := runQuick_sound (by decide) (by decide) G h92 b6_93 step6_93
  have h94 := runQuick_sound (by decide) (by decide) G h93 b6_94 step6_94
  have h95 := runQuick_sound (by decide) (by decide) G h94 b6_95 step6_95
  have h96 := runQuick_sound (by decide) (by decide) G h95 b6_96 step6_96
  have h97 := runQuick_sound (by decide) (by decide) G h96 b6_97 step6_97
  have h98 := runQuick_sound (by decide) (by decide) G h97 b6_98 step6_98
  have h99 := runQuick_sound (by decide) (by decide) G h98 b6_99 step6_99
  have h100 := runQuick_sound (by decide) (by decide) G h99 b6_100 step6_100
  have h101 := runQuick_sound (by decide) (by decide) G h100 b6_101 step6_101
  have h102 := runQuick_sound (by decide) (by decide) G h101 b6_102 step6_102
  have h103 := runQuick_sound (by decide) (by decide) G h102 b6_103 step6_103
  have h104 := runQuick_sound (by decide) (by decide) G h103 b6_104 step6_104
  have h105 := runQuick_sound (by decide) (by decide) G h104 b6_105 step6_105
  have h106 := runQuick_sound (by decide) (by decide) G h105 b6_106 step6_106
  have h107 := runQuick_sound (by decide) (by decide) G h106 b6_107 step6_107
  have h108 := runQuick_sound (by decide) (by decide) G h107 b6_108 step6_108
  have h109 := runQuick_sound (by decide) (by decide) G h108 b6_109 step6_109
  have h110 := runQuick_sound (by decide) (by decide) G h109 b6_110 step6_110
  have h111 := runQuick_sound (by decide) (by decide) G h110 b6_111 step6_111
  have h112 := runQuick_sound (by decide) (by decide) G h111 b6_112 step6_112
  have h113 := runQuick_sound (by decide) (by decide) G h112 b6_113 step6_113
  have h114 := runQuick_sound (by decide) (by decide) G h113 b6_114 step6_114
  have h115 := runQuick_sound (by decide) (by decide) G h114 b6_115 step6_115
  have h116 := runQuick_sound (by decide) (by decide) G h115 b6_116 step6_116
  have h117 := runQuick_sound (by decide) (by decide) G h116 b6_117 step6_117
  have h118 := runQuick_sound (by decide) (by decide) G h117 b6_118 step6_118
  have h119 := runQuick_sound (by decide) (by decide) G h118 b6_119 step6_119
  have h120 := runQuick_sound (by decide) (by decide) G h119 b6_120 step6_120
  have h121 := runQuick_sound (by decide) (by decide) G h120 b6_121 step6_121
  have h122 := runQuick_sound (by decide) (by decide) G h121 b6_122 step6_122
  have h123 := runQuick_sound (by decide) (by decide) G h122 b6_123 step6_123
  have h124 := runQuick_sound (by decide) (by decide) G h123 b6_124 step6_124
  have h125 := runQuick_sound (by decide) (by decide) G h124 b6_125 step6_125
  have h126 := runQuick_sound (by decide) (by decide) G h125 b6_126 step6_126
  have h127 := runQuick_sound (by decide) (by decide) G h126 b6_127 step6_127
  have h128 := runQuick_sound (by decide) (by decide) G h127 b6_128 step6_128
  have h129 := runQuick_sound (by decide) (by decide) G h128 b6_129 step6_129
  have h130 := runQuick_sound (by decide) (by decide) G h129 b6_130 step6_130
  have h131 := runQuick_sound (by decide) (by decide) G h130 b6_131 step6_131
  have h132 := runQuick_sound (by decide) (by decide) G h131 b6_132 step6_132
  have h133 := runQuick_sound (by decide) (by decide) G h132 b6_133 step6_133
  have h134 := runQuick_sound (by decide) (by decide) G h133 b6_134 step6_134
  have h135 := runQuick_sound (by decide) (by decide) G h134 b6_135 step6_135
  have h136 := runQuick_sound (by decide) (by decide) G h135 b6_136 step6_136
  have h137 := runQuick_sound (by decide) (by decide) G h136 b6_137 step6_137
  have h138 := runQuick_sound (by decide) (by decide) G h137 b6_138 step6_138
  have h139 := runQuick_sound (by decide) (by decide) G h138 b6_139 step6_139
  have h140 := runQuick_sound (by decide) (by decide) G h139 b6_140 step6_140
  have h141 := runQuick_sound (by decide) (by decide) G h140 b6_141 step6_141
  have h142 := runQuick_sound (by decide) (by decide) G h141 b6_142 step6_142
  have h143 := runQuick_sound (by decide) (by decide) G h142 b6_143 step6_143
  have h144 := runQuick_sound (by decide) (by decide) G h143 b6_144 step6_144
  have h145 := runQuick_sound (by decide) (by decide) G h144 b6_145 step6_145
  have h146 := runQuick_sound (by decide) (by decide) G h145 b6_146 step6_146
  have h147 := runQuick_sound (by decide) (by decide) G h146 b6_147 step6_147
  have h148 := runQuick_sound (by decide) (by decide) G h147 b6_148 step6_148
  have h149 := runQuick_sound (by decide) (by decide) G h148 b6_149 step6_149
  have h150 := runQuick_sound (by decide) (by decide) G h149 b6_150 step6_150
  have h151 := runQuick_sound (by decide) (by decide) G h150 b6_151 step6_151
  have h152 := runQuick_sound (by decide) (by decide) G h151 b6_152 step6_152
  have h153 := runQuick_sound (by decide) (by decide) G h152 b6_153 step6_153
  have h154 := runQuick_sound (by decide) (by decide) G h153 b6_154 step6_154
  have h155 := runQuick_sound (by decide) (by decide) G h154 b6_155 step6_155
  have h156 := runQuick_sound (by decide) (by decide) G h155 b6_156 step6_156
  have h157 := runQuick_sound (by decide) (by decide) G h156 b6_157 step6_157
  have h158 := runQuick_sound (by decide) (by decide) G h157 b6_158 step6_158
  have h159 := runQuick_sound (by decide) (by decide) G h158 b6_159 step6_159
  have h160 := runQuick_sound (by decide) (by decide) G h159 b6_160 step6_160
  have h161 := runQuick_sound (by decide) (by decide) G h160 b6_161 step6_161
  have h162 := runQuick_sound (by decide) (by decide) G h161 b6_162 step6_162
  have h163 := runQuick_sound (by decide) (by decide) G h162 b6_163 step6_163
  have h164 := runQuick_sound (by decide) (by decide) G h163 b6_164 step6_164
  have h165 := runQuick_sound (by decide) (by decide) G h164 b6_165 step6_165
  have h166 := runQuick_sound (by decide) (by decide) G h165 b6_166 step6_166
  have h167 := runQuick_sound (by decide) (by decide) G h166 b6_167 step6_167
  have h168 := runQuick_sound (by decide) (by decide) G h167 b6_168 step6_168
  have h169 := runQuick_sound (by decide) (by decide) G h168 b6_169 step6_169
  have h170 := runQuick_sound (by decide) (by decide) G h169 b6_170 step6_170
  have h171 := runQuick_sound (by decide) (by decide) G h170 b6_171 step6_171
  have h172 := runQuick_sound (by decide) (by decide) G h171 b6_172 step6_172
  have h173 := runQuick_sound (by decide) (by decide) G h172 b6_173 step6_173
  have h174 := runQuick_sound (by decide) (by decide) G h173 b6_174 step6_174
  have h175 := runQuick_sound (by decide) (by decide) G h174 b6_175 step6_175
  have h176 := runQuick_sound (by decide) (by decide) G h175 b6_176 step6_176
  have h177 := runQuick_sound (by decide) (by decide) G h176 b6_177 step6_177
  have h178 := runQuick_sound (by decide) (by decide) G h177 b6_178 step6_178
  have h179 := runQuick_sound (by decide) (by decide) G h178 b6_179 step6_179
  have h180 := runQuick_sound (by decide) (by decide) G h179 b6_180 step6_180
  have h181 := runQuick_sound (by decide) (by decide) G h180 b6_181 step6_181
  have h182 := runQuick_sound (by decide) (by decide) G h181 b6_182 step6_182
  have h183 := runQuick_sound (by decide) (by decide) G h182 b6_183 step6_183
  have h184 := runQuick_sound (by decide) (by decide) G h183 b6_184 step6_184
  have h185 := runQuick_sound (by decide) (by decide) G h184 b6_185 step6_185
  have h186 := runQuick_sound (by decide) (by decide) G h185 b6_186 step6_186
  have h187 := runQuick_sound (by decide) (by decide) G h186 b6_187 step6_187
  have h188 := runQuick_sound (by decide) (by decide) G h187 b6_188 step6_188
  have h189 := runQuick_sound (by decide) (by decide) G h188 b6_189 step6_189
  have h190 := runQuick_sound (by decide) (by decide) G h189 b6_190 step6_190
  have h191 := runQuick_sound (by decide) (by decide) G h190 b6_191 step6_191
  have h192 := runQuick_sound (by decide) (by decide) G h191 b6_192 step6_192
  have h193 := runQuick_sound (by decide) (by decide) G h192 b6_193 step6_193
  have h194 := runQuick_sound (by decide) (by decide) G h193 b6_194 step6_194
  have h195 := runQuick_sound (by decide) (by decide) G h194 b6_195 step6_195
  apply final (by decide) G h195
  apply closeMargin last6 (combineMargin (combineMargin (combineMargin (combineMargin (combineMargin (combineMargin (combineMargin (combineMargin mc6_0_191 mc6_92_191) (combineMargin mc6_184_191 mc6_276_192)) (combineMargin (combineMargin mc6_369_194 mc6_461_191) (combineMargin mc6_554_191 mc6_646_194))) (combineMargin (combineMargin (combineMargin mc6_739_191 mc6_831_191) (combineMargin mc6_923_193 mc6_1015_194)) (combineMargin (combineMargin mc6_1108_192 mc6_1200_194) (combineMargin mc6_1293_192 mc6_1385_194)))) (combineMargin (combineMargin (combineMargin (combineMargin mc6_1478_195 mc6_1570_195) (combineMargin mc6_1662_195 mc6_1754_191)) (combineMargin (combineMargin mc6_1847_191 mc6_1939_192) (combineMargin mc6_2032_194 mc6_2124_191))) (combineMargin (combineMargin (combineMargin mc6_2217_192 mc6_2309_194) (combineMargin mc6_2401_191 mc6_2493_192)) (combineMargin (combineMargin mc6_2586_194 mc6_2678_193) (combineMargin mc6_2771_194 mc6_2863_195))))) (combineMargin (combineMargin (combineMargin (combineMargin (combineMargin mc6_2956_195 mc6_3048_195) (combineMargin mc6_3140_191 mc6_3232_191)) (combineMargin (combineMargin mc6_3325_194 mc6_3417_191) (combineMargin mc6_3510_192 mc6_3602_194))) (combineMargin (combineMargin (combineMargin mc6_3695_193 mc6_3787_194) (combineMargin mc6_3879_195 mc6_3971_195)) (combineMargin (combineMargin mc6_4064_195 mc6_4156_191) (combineMargin mc6_4249_192 mc6_4341_194)))) (combineMargin (combineMargin (combineMargin (combineMargin mc6_4434_191 mc6_4526_194) (combineMargin mc6_4618_192 mc6_4710_194)) (combineMargin (combineMargin mc6_4803_195 mc6_4895_195) (combineMargin mc6_4988_195 mc6_5080_191))) (combineMargin (combineMargin (combineMargin mc6_5173_194 mc6_5265_191) (combineMargin mc6_5358_194 mc6_5450_193)) (combineMargin (combineMargin mc6_5543_195 mc6_5635_195) (combineMargin mc6_5728_195 mc6_5820_194)))))) (combineMargin (combineMargin (combineMargin (combineMargin (combineMargin (combineMargin mc6_5913_195 mc6_6005_195) (combineMargin mc6_6097_195 mc6_6189_195)) (combineMargin (combineMargin mc6_6282_195 mc6_6374_195) (combineMargin mc6_6467_195 mc6_6559_195))) (combineMargin (combineMargin (combineMargin mc6_6652_195 mc6_6744_195) (combineMargin mc6_6836_191 mc6_6928_192)) (combineMargin (combineMargin mc6_7021_194 mc6_7113_191) (combineMargin mc6_7206_191 mc6_7298_194)))) (combineMargin (combineMargin (combineMargin (combineMargin mc6_7391_191 mc6_7483_192) (combineMargin mc6_7575_194 mc6_7667_193)) (combineMargin (combineMargin mc6_7760_195 mc6_7852_195) (combineMargin mc6_7945_195 mc6_8037_195))) (combineMargin (combineMargin (combineMargin mc6_8130_191 mc6_8222_191) (combineMargin mc6_8314_194 mc6_8406_191)) (combineMargin (combineMargin mc6_8499_192 mc6_8591_194) (combineMargin mc6_8684_192 mc6_8776_194))))) (combineMargin (combineMargin (combineMargin (combineMargin (combineMargin mc6_8869_195 mc6_8961_195) (combineMargin mc6_9053_195 mc6_9145_191)) (combineMargin (combineMargin mc6_9238_192 mc6_9330_194) (combineMargin mc6_9423_191 mc6_9515_194))) (combineMargin (combineMargin (combineMargin mc6_9608_192 mc6_9700_195) (combineMargin mc6_9792_193 mc6_9884_195)) (combineMargin (combineMargin mc6_9977_195 mc6_10069_195) (combineMargin mc6_10162_192 mc6_10254_194)))) (combineMargin (combineMargin (combineMargin (combineMargin mc6_10347_194 mc6_10439_192) (combineMargin mc6_10531_195 mc6_10623_195)) (combineMargin (combineMargin mc6_10716_195 mc6_10808_194) (combineMargin mc6_10901_193 mc6_10993_195))) (combineMargin (combineMargin (combineMargin mc6_11086_195 mc6_11178_195) (combineMargin mc6_11271_195 mc6_11363_195)) (combineMargin (combineMargin mc6_11456_195 mc6_11548_195) (combineMargin mc6_11641_195 mc6_11733_195))))))) (combineMargin (combineMargin (combineMargin (combineMargin (combineMargin (combineMargin (combineMargin mc6_11826_191 mc6_11918_192) (combineMargin mc6_12010_194 mc6_12102_191)) (combineMargin (combineMargin mc6_12195_192 mc6_12287_194) (combineMargin mc6_12380_194 mc6_12472_192))) (combineMargin (combineMargin (combineMargin mc6_12565_195 mc6_12657_195) (combineMargin mc6_12749_195 mc6_12841_191)) (combineMargin (combineMargin mc6_12934_194 mc6_13026_191) (combineMargin mc6_13119_192 mc6_13211_194)))) (combineMargin (combineMargin (combineMargin (combineMargin mc6_13304_192 mc6_13396_194) (combineMargin mc6_13488_195 mc6_13580_195)) (combineMargin (combineMargin mc6_13673_195 mc6_13765_191) (combineMargin mc6_13858_194 mc6_13950_192))) (combineMargin (combineMargin (combineMargin mc6_14043_194 mc6_14135_194) (combineMargin mc6_14227_194 mc6_14319_194)) (combineMargin (combineMargin mc6_14412_192 mc6_14504_195) (combineMargin mc6_14597_194 mc6_14689_194))))) (combineMargin (combineMargin (combineMargin (combineMargin (combineMargin mc6_14782_194 mc6_14874_194) (combineMargin mc6_14966_194 mc6_15058_193)) (combineMargin (combineMargin mc6_15151_194 mc6_15243_190) (combineMargin mc6_15336_188 mc6_15428_191))) (combineMargin (combineMargin (combineMargin mc6_15521_192 mc6_15613_194) (combineMargin mc6_15705_191 mc6_15797_192)) (combineMargin (combineMargin mc6_15890_194 mc6_15982_194) (combineMargin mc6_16075_192 mc6_16167_195)))) (combineMargin (combineMargin (combineMargin (combineMargin mc6_16260_195 mc6_16352_195) (combineMargin mc6_16444_192 mc6_16536_194)) (combineMargin (combineMargin mc6_16629_193 mc6_16721_194) (combineMargin mc6_16814_194 mc6_16906_194))) (combineMargin (combineMargin (combineMargin mc6_16999_194 mc6_17091_195) (combineMargin mc6_17184_192 mc6_17276_193)) (combineMargin (combineMargin mc6_17369_188 mc6_17461_192) (combineMargin mc6_17554_192 mc6_17646_186)))))) (combineMargin (combineMargin (combineMargin (combineMargin (combineMargin (combineMargin mc6_17739_186 mc6_17831_186) (combineMargin mc6_17923_186 mc6_18015_191)) (combineMargin (combineMargin mc6_18108_191 mc6_18200_194) (combineMargin mc6_18293_191 mc6_18385_195))) (combineMargin (combineMargin (combineMargin mc6_18478_193 mc6_18570_195) (combineMargin mc6_18662_195 mc6_18754_195)) (combineMargin (combineMargin mc6_18847_192 mc6_18939_194) (combineMargin mc6_19032_194 mc6_19124_195)))) (combineMargin (combineMargin (combineMargin (combineMargin mc6_19217_194 mc6_19309_194) (combineMargin mc6_19401_193 mc6_19493_195)) (combineMargin (combineMargin mc6_19586_193 mc6_19678_193) (combineMargin mc6_19771_187 mc6_19863_192))) (combineMargin (combineMargin (combineMargin mc6_19956_192 mc6_20048_184) (combineMargin mc6_20141_184 mc6_20233_182)) (combineMargin (combineMargin mc6_20326_171 mc6_20418_191) (combineMargin mc6_20511_193 mc6_20603_195))))) (combineMargin (combineMargin (combineMargin (combineMargin (combineMargin mc6_20696_193 mc6_20788_192) (combineMargin mc6_20880_191 mc6_20972_195)) (combineMargin (combineMargin mc6_21065_192 mc6_21157_192) (combineMargin mc6_21250_183 mc6_21342_192))) (combineMargin (combineMargin (combineMargin mc6_21435_192 mc6_21527_184) (combineMargin mc6_21619_184 mc6_21711_183)) (combineMargin (combineMargin mc6_21804_182 mc6_21896_192) (combineMargin mc6_21989_192 mc6_22081_192)))) (combineMargin (combineMargin (combineMargin (combineMargin mc6_22174_179 mc6_22266_192) (combineMargin mc6_22358_192 mc6_22450_183)) (combineMargin (combineMargin mc6_22543_184 mc6_22635_182) (combineMargin mc6_22728_179 mc6_22820_192))) (combineMargin (combineMargin (combineMargin mc6_22913_184 mc6_23005_184) (combineMargin mc6_23098_184 mc6_23190_164)) (combineMargin (combineMargin mc6_23283_182 mc6_23375_184) (combineMargin mc6_23468_164 mc6_23560_158))))))))
  decide +kernel


#print axioms Four.LP.stable_base2
#print axioms Four.LP.stable_base3
#print axioms Four.LP.stable_base4
#print axioms Four.LP.stable_base5
#print axioms Four.LP.stable_base6

end LP

end Four
