import AbsentSumPart0
import AbsentSumPart1
import AbsentSumPart2
import AbsentSumPart3
import AbsentSumPart4
import AbsentSumPart5
import AbsentSumPart6
import AbsentSumPart7
import AbsentSumPart8
import AbsentSumPart9
import AbsentSumPart10
import AbsentSumPart11
import AbsentSumPart12
import AbsentSumPart13
import AbsentSumPart14
import AbsentSumPart15
import AbsentSumPart16
import AbsentSumPart17
import AbsentSumPart18
import AbsentSumPart19
import AbsentSumPart20
import AbsentSumPart21
import AbsentSumPart22
import AbsentSumPart23
import AbsentSumPart24
import AbsentSumPart25
import AbsentSumPart26
import AbsentSumPart27
import AbsentSumPart28
import AbsentSumPart29
import AbsentSumPart30
import AbsentSumPart31
import AbsentWalk1
import AbsentWalk2
import AbsentWalk3
import AbsentWalk4
import AbsentWalk5
import AbsentWalk6
import AbsentWalk7
import AbsentWalk8
import AbsentWalk9
import AbsentWalk10
import AbsentWalk11
import AbsentWalk12
import AbsentWalk13
import AbsentWalk14
import AbsentWalk15
import AbsentWalk16
import AbsentWalk17
import AbsentWalk18
import AbsentWalk19
import AbsentWalk20
import AbsentWalk21
import AbsentWalk22
import AbsentWalk23
import AbsentWalk24
import AbsentWalk25
import AbsentWalk26
import AbsentWalk27
import AbsentWalk28
import AbsentWalk29
import AbsentWalk30
import AbsentWalk31
import AbsentWalk32
import AbsentWalk33
import AbsentWalk34
import AbsentWalk35
import AbsentWalk36
import AbsentWalk37
import AbsentWalk38
import AbsentWalk39
import AbsentWalk40
import AbsentWalk41
import AbsentWalk42
import AbsentWalk43
import AbsentWalk44
import AbsentWalk45
import AbsentWalk46
import AbsentWalk47
import AbsentWalk48
import AbsentWalk49
import AbsentWalk50
import AbsentWalk51
import AbsentWalk52
import AbsentWalk53
import AbsentWalk54
import AbsentWalk55
import AbsentWalk56
import AbsentWalk57
import AbsentWalk58
import AbsentWalk59
import AbsentWalk60
import AbsentWalk61
import AbsentWalk62
import AbsentWalk63
import AbsentWalk64
import AbsentWalk65
import AbsentWalk66
import AbsentWalk67
import AbsentWalk68
import AbsentWalk69
import AbsentWalk70
import AbsentWalk71
import AbsentWalk72
import AbsentWalk73
import AbsentWalk74
import AbsentWalk75
import AbsentWalk76
import AbsentWalk77
import AbsentWalk78
import AbsentWalk79
import AbsentWalk80
import AbsentWalk81
import AbsentWalk82
import AbsentWalk83
import AbsentWalk84
import AbsentWalk85
import AbsentWalk86
import AbsentWalk87
import AbsentWalk88
import AbsentWalk89
import AbsentWalk90
import AbsentWalk91
import AbsentWalk92
import AbsentWalk93
import AbsentWalk94
import AbsentWalk95
import AbsentWalk96
import AbsentWalk97
import AbsentWalk98
import AbsentWalk99
import AbsentWalk100
import AbsentWalk101
import AbsentWalk102
import AbsentWalk103
import AbsentWalk104
import AbsentWalk105
import AbsentWalk106
import AbsentWalk107
import AbsentWalk108
import AbsentWalk109
import AbsentWalk110
import AbsentWalk111
import AbsentWalk112
import AbsentWalk113
import AbsentWalk114
import AbsentWalk115
import AbsentWalk116
import AbsentWalk117
import AbsentWalk118
import AbsentWalk119
import AbsentWalk120
import AbsentWalk121
import AbsentWalk122
import AbsentWalk123
import AbsentWalk124
import AbsentWalk125
import AbsentWalk126
import AbsentWalk127
import AbsentWalk128
import AbsentWalk129
import AbsentWalk130
import AbsentWalk131
import AbsentWalk132
import AbsentWalk133
import AbsentWalk134
import AbsentWalk135
import AbsentWalk136
import AbsentWalk137
import AbsentWalk138
import AbsentWalk139
import AbsentWalk140
import AbsentWalk141
import AbsentWalk142
import AbsentWalk143
import AbsentWalk144
import AbsentWalk145

namespace Four.Grid
namespace Absent
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option Elab.async false
set_option exponentiation.threshold 16384
lemma last : afterRun 29 7 380083219112251692079178588129730597109471742267457 100000000 902980 sLast = true := by
  apply exactReport (attach (attach (attach (attach (attach region0 region1) (attach region2 region3)) (attach (attach region4 region5) (attach region6 region7))) (attach (attach (attach region8 region9) (attach region10 region11)) (attach (attach region12 region13) (attach region14 region15)))) (attach (attach (attach (attach region16 region17) (attach region18 region19)) (attach (attach region20 region21) (attach region22 region23))) (attach (attach (attach region24 region25) (attach region26 region27)) (attach (attach region28 region29) (attach region30 region31)))))
  decide +kernel
theorem solve {F : Family 29} (G : Game F 7) (v24661 : face 29 2660582513570776187729954631707601103525993898835968 ∉ F)
    (non : (outs F).Nonempty) : F.card ≤ 902979 := by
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
  have h33 := walk33 G h32
  have h34 := walk34 G h33
  have h35 := walk35 G h34
  have h36 := walk36 G h35
  have h37 := walk37 G h36
  have h38 := walk38 G h37
  have h39 := walk39 G h38
  have h40 := walk40 G h39
  have h41 := walk41 G h40
  have h42 := walk42 G h41
  have h43 := walk43 G h42
  have h44 := walk44 G h43
  have h45 := walk45 G h44
  have h46 := walk46 G h45
  have h47 := walk47 G h46
  have h48 := walk48 G h47
  have h49 := walk49 G h48
  have h50 := walk50 G h49
  have h51 := walk51 G h50
  have h52 := walk52 G h51
  have h53 := walk53 G h52
  have h54 := walk54 G h53
  have h55 := walk55 G h54
  have h56 := walk56 G h55
  have h57 := walk57 G h56
  have h58 := walk58 G h57
  have h59 := walk59 G h58
  have h60 := walk60 G h59
  have h61 := walk61 G h60
  have h62 := walk62 G h61
  have h63 := walk63 G h62
  have h64 := walk64 G h63
  have h65 := walk65 G h64
  have h66 := walk66 G h65
  have h67 := walk67 G h66
  have h68 := walk68 G h67
  have h69 := walk69 G h68
  have h70 := walk70 G h69
  have h71 := walk71 G h70
  have h72 := walk72 G h71
  have h73 := walk73 G h72
  have h74 := walk74 G h73
  have h75 := walk75 G h74
  have h76 := walk76 G h75
  have h77 := walk77 G h76
  have h78 := walk78 G h77
  have h79 := walk79 G h78
  have h80 := walk80 G h79
  have h81 := walk81 G h80
  have h82 := walk82 G h81
  have h83 := walk83 G h82
  have h84 := walk84 G h83
  have h85 := walk85 G h84
  have h86 := walk86 G h85
  have h87 := walk87 G h86
  have h88 := walk88 G h87
  have h89 := walk89 G h88
  have h90 := walk90 G h89
  have h91 := walk91 G h90
  have h92 := walk92 G h91
  have h93 := walk93 G h92
  have h94 := walk94 G h93
  have h95 := walk95 G h94
  have h96 := walk96 G h95
  have h97 := walk97 G h96
  have h98 := walk98 G h97
  have h99 := walk99 G h98
  have h100 := walk100 G h99
  have h101 := walk101 G h100
  have h102 := walk102 G h101
  have h103 := walk103 G h102
  have h104 := walk104 G h103
  have h105 := walk105 G h104
  have h106 := walk106 G h105
  have h107 := walk107 G h106
  have h108 := walk108 G h107
  have h109 := walk109 G h108
  have h110 := walk110 G h109
  have h111 := walk111 G h110
  have h112 := walk112 G h111
  have h113 := walk113 G h112
  have h114 := walk114 G h113
  have h115 := walk115 G h114
  have h116 := walk116 G h115
  have h117 := walk117 G h116
  have h118 := walk118 G h117
  have h119 := walk119 G h118
  have h120 := walk120 G h119
  have h121 := walk121 G h120
  have h122 := walk122 G h121
  have h123 := walk123 G h122
  have h124 := walk124 G h123
  have h125 := walk125 G h124
  have h126 := walk126 G h125
  have h127 := walk127 G h126
  have h128 := walk128 G h127
  have h129 := walk129 G h128
  have h130 := walk130 G h129
  have h131 := walk131 G h130
  have h132 := walk132 G h131
  have h133 := walk133 G h132
  have h134 := walk134 G h133
  have h135 := walk135 G h134
  have h136 := walk136 G h135
  have h137 := walk137 G h136
  have h138 := walk138 G h137
  have h139 := walk139 G h138
  have h140 := walk140 G h139
  have h141 := walk141 G h140
  have h142 := walk142 G h141
  have h143 := walk143 G h142
  have h144 := walk144 G h143
  have h145 := walk145 G h144
  have h146 := h145.absent (i:=33181) (h:=5625200000000) v24661 (by rfl)
  have E := G.out0 (z:=2660582536225501490205463588802620110158718256283648) non (by rfl) (by decide +kernel)
  have f : face 29 (((cancel s865 33181 5625200000000)).t.get 92159).hi ∈ F := E
  have v := last
  rw [← receipt] at v
  exact Nat.le_of_lt_succ (witnessStrict G h146 f (by decide) v)

#print axioms solve
end Absent
end Four.Grid
