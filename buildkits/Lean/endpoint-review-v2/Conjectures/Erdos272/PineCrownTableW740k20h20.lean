module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 743, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW740k20h20 : Mid.Policy := ⟨740, 743, 8, 5, 9135, 99017, false⟩

private theorem gainW740k20h20 : WorstPoint.Gram.checkGain false 20 43888 740 4 = true := by
  decide +kernel

private theorem tollW740k20h20 : WorstPoint.hitToll policyW740k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW740k20h20_0 : entry false policyW740k20h20 20 20 254000 141989 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_1 : entry false policyW740k20h20 20 20 141989 124335 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_2 : entry false policyW740k20h20 20 20 124335 112283 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_3 : entry false policyW740k20h20 20 20 112283 103555 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_4 : entry false policyW740k20h20 20 20 103555 98374 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_5 : entry false policyW740k20h20 20 20 98374 95572 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_6 : entry false policyW740k20h20 20 20 95572 94014 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_7 : entry false policyW740k20h20 20 20 94014 93239 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_8 : entry false policyW740k20h20 20 20 93239 92860 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_9 : entry false policyW740k20h20 20 20 92860 92620 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_11 : entry false policyW740k20h20 20 20 92620 87515 5 1999 0 103289 = true := by
  decide +kernel

private theorem partW740k20h20_12 : entry false policyW740k20h20 20 20 87515 85119 5 1999 0 103289 = true := by
  decide +kernel

private theorem partW740k20h20_13 : entry false policyW740k20h20 20 20 85119 83987 5 1999 0 103289 = true := by
  decide +kernel

private theorem partW740k20h20_14 : entry false policyW740k20h20 20 20 83987 83603 5 1999 0 103289 = true := by
  decide +kernel

private theorem partW740k20h20_16 : entry false policyW740k20h20 20 20 83603 80710 5 1999 0 51644 = true := by
  decide +kernel

private theorem partW740k20h20_17 : entry false policyW740k20h20 20 20 80710 77599 5 1229215 0 51644 = true := by
  decide +kernel

private theorem partW740k20h20_18 : entry false policyW740k20h20 20 20 77599 75925 5 1166652 0 51644 = true := by
  decide +kernel

private theorem partW740k20h20_19 : entry false policyW740k20h20 20 20 75925 73471 5 1141364 0 51644 = true := by
  decide +kernel

private theorem partW740k20h20_20 : entry false policyW740k20h20 20 20 73471 69810 5 1109460 0 51644 = true := by
  decide +kernel

private theorem partW740k20h20_21 : entry false policyW740k20h20 20 20 69810 64510 5 1069002 0 51644 = true := by
  decide +kernel

private theorem partW740k20h20_22 : entry false policyW740k20h20 20 20 64510 56668 5 1019624 0 51644 = true := by
  decide +kernel

private theorem partW740k20h20_23 : entry false policyW740k20h20 20 20 56668 45099 5 955002 0 51644 = true := by
  decide +kernel

private theorem partW740k20h20_24 : entry false policyW740k20h20 20 20 45099 26834 5 852262 0 51644 = true := by
  decide +kernel

private theorem partW740k20h20_25 : entry false policyW740k20h20 20 20 26834 0 4 658044 0 51644 = true := by
  decide +kernel

private theorem partW740k20h20_26 : entry false policyW740k20h20 20 20 83603 82960 5 1999 51644 103289 = true := by
  decide +kernel

private theorem partW740k20h20_27 : entry false policyW740k20h20 20 20 82960 82707 5 1999 51644 103289 = true := by
  decide +kernel

private theorem partW740k20h20_29 : entry false policyW740k20h20 20 20 82707 80896 5 1999 51644 77466 = true := by
  decide +kernel

private theorem partW740k20h20_30 : entry false policyW740k20h20 20 20 80896 78323 5 1234235 51644 77466 = true := by
  decide +kernel

private theorem partW740k20h20_31 : entry false policyW740k20h20 20 20 78323 76852 5 1178891 51644 77466 = true := by
  decide +kernel

private theorem partW740k20h20_32 : entry false policyW740k20h20 20 20 76852 75326 5 1154916 51644 77466 = true := by
  decide +kernel

private theorem partW740k20h20_33 : entry false policyW740k20h20 20 20 75326 73127 5 1133100 51644 77466 = true := by
  decide +kernel

private theorem partW740k20h20_34 : entry false policyW740k20h20 20 20 73127 69872 5 1105350 51644 77466 = true := by
  decide +kernel

private theorem partW740k20h20_35 : entry false policyW740k20h20 20 20 69872 65099 5 1069636 51644 77466 = true := by
  decide +kernel

private theorem partW740k20h20_36 : entry false policyW740k20h20 20 20 65099 57968 5 1024716 51644 77466 = true := by
  decide +kernel

private theorem partW740k20h20_37 : entry false policyW740k20h20 20 20 57968 47351 5 965862 51644 77466 = true := by
  decide +kernel

private theorem partW740k20h20_38 : entry false policyW740k20h20 20 20 47351 30399 5 873212 51644 77466 = true := by
  decide +kernel

private theorem partW740k20h20_39 : entry false policyW740k20h20 20 20 30399 0 4 700214 51644 77466 = true := by
  decide +kernel

private theorem chainW740k20h20_37 : ChainAt false policyW740k20h20 20 20 57968 51644 77466 :=
  ChainAt.cons partW740k20h20_37 (ChainAt.cons partW740k20h20_38 (ChainAt.endAt partW740k20h20_39))

private theorem partW740k20h20_40 : entry false policyW740k20h20 20 20 82707 81884 5 1999 77466 103289 = true := by
  decide +kernel

private theorem partW740k20h20_41 : entry false policyW740k20h20 20 20 81884 79814 5 1267255 77466 103289 = true := by
  decide +kernel

private theorem partW740k20h20_42 : entry false policyW740k20h20 20 20 79814 78597 5 1207881 77466 103289 = true := by
  decide +kernel

private theorem partW740k20h20_43 : entry false policyW740k20h20 20 20 78597 77932 5 1183787 77466 103289 = true := by
  decide +kernel

private theorem partW740k20h20_44 : entry false policyW740k20h20 20 20 77932 77545 5 1172163 77466 103289 = true := by
  decide +kernel

private theorem partW740k20h20_45 : entry false policyW740k20h20 20 20 77545 77195 5 1165776 77466 103289 = true := by
  decide +kernel

private theorem partW740k20h20_46 : entry false policyW740k20h20 20 20 77195 76685 5 1160204 77466 103289 = true := by
  decide +kernel

private theorem partW740k20h20_47 : entry false policyW740k20h20 20 20 76685 75908 5 1152398 77466 103289 = true := by
  decide +kernel

private theorem partW740k20h20_48 : entry false policyW740k20h20 20 20 75908 74754 5 1141124 77466 103289 = true := by
  decide +kernel

private theorem partW740k20h20_49 : entry false policyW740k20h20 20 20 74754 73094 5 1125520 77466 103289 = true := by
  decide +kernel

private theorem partW740k20h20_50 : entry false policyW740k20h20 20 20 73094 70507 5 1104958 77466 103289 = true := by
  decide +kernel

private theorem partW740k20h20_51 : entry false policyW740k20h20 20 20 70507 66650 5 1076208 77466 103289 = true := by
  decide +kernel

private theorem partW740k20h20_52 : entry false policyW740k20h20 20 20 66650 60891 5 1038554 77466 103289 = true := by
  decide +kernel

private theorem partW740k20h20_53 : entry false policyW740k20h20 20 20 60891 52063 5 989846 77466 103289 = true := by
  decide +kernel

private theorem partW740k20h20_54 : entry false policyW740k20h20 20 20 52063 38010 5 915494 77466 103289 = true := by
  decide +kernel

private theorem partW740k20h20_55 : entry false policyW740k20h20 20 20 38010 10838 5 782648 77466 103289 = true := by
  decide +kernel

private theorem chainW740k20h20_56 : ChainAt false policyW740k20h20 20 20 10838 77466 103289 :=
  ChainAt.close (by decide +kernel : min 103289 (Maple.exteriorCost 10838) < 77466)

private theorem chainW740k20h20_48 : ChainAt false policyW740k20h20 20 20 75908 77466 103289 :=
  ChainAt.cons partW740k20h20_48 (ChainAt.cons partW740k20h20_49 (ChainAt.cons partW740k20h20_50 (ChainAt.cons partW740k20h20_51 (ChainAt.cons partW740k20h20_52 (ChainAt.cons partW740k20h20_53 (ChainAt.cons partW740k20h20_54 (ChainAt.cons partW740k20h20_55 (chainW740k20h20_56))))))))

private theorem chainW740k20h20_28 : ChainAt false policyW740k20h20 20 20 82707 51644 103289 :=
  ChainAt.split (mid:=77466) (ChainAt.cons partW740k20h20_29 (ChainAt.cons partW740k20h20_30 (ChainAt.cons partW740k20h20_31 (ChainAt.cons partW740k20h20_32 (ChainAt.cons partW740k20h20_33 (ChainAt.cons partW740k20h20_34 (ChainAt.cons partW740k20h20_35 (ChainAt.cons partW740k20h20_36 (chainW740k20h20_37))))))))) (ChainAt.cons partW740k20h20_40 (ChainAt.cons partW740k20h20_41 (ChainAt.cons partW740k20h20_42 (ChainAt.cons partW740k20h20_43 (ChainAt.cons partW740k20h20_44 (ChainAt.cons partW740k20h20_45 (ChainAt.cons partW740k20h20_46 (ChainAt.cons partW740k20h20_47 (chainW740k20h20_48)))))))))

private theorem chainW740k20h20_15 : ChainAt false policyW740k20h20 20 20 83603 0 103289 :=
  ChainAt.split (mid:=51644) (ChainAt.cons partW740k20h20_16 (ChainAt.cons partW740k20h20_17 (ChainAt.cons partW740k20h20_18 (ChainAt.cons partW740k20h20_19 (ChainAt.cons partW740k20h20_20 (ChainAt.cons partW740k20h20_21 (ChainAt.cons partW740k20h20_22 (ChainAt.cons partW740k20h20_23 (ChainAt.cons partW740k20h20_24 (ChainAt.endAt partW740k20h20_25)))))))))) (ChainAt.cons partW740k20h20_26 (ChainAt.cons partW740k20h20_27 (chainW740k20h20_28)))

private theorem chainW740k20h20_13 : ChainAt false policyW740k20h20 20 20 85119 0 103289 :=
  ChainAt.cons partW740k20h20_13 (ChainAt.cons partW740k20h20_14 (chainW740k20h20_15))

private theorem partW740k20h20_57 : entry false policyW740k20h20 20 20 92620 91464 5 1999 103289 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_58 : entry false policyW740k20h20 20 20 91464 90812 5 1999 103289 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_59 : entry false policyW740k20h20 20 20 90812 90496 5 1999 103289 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_60 : entry false policyW740k20h20 20 20 90496 89901 5 1999 103289 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_61 : entry false policyW740k20h20 20 20 89901 89590 5 1999 103289 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_63 : entry false policyW740k20h20 20 20 89590 87135 5 1999 103289 151133 = true := by
  decide +kernel

private theorem partW740k20h20_64 : entry false policyW740k20h20 20 20 87135 86058 5 1999 103289 151133 = true := by
  decide +kernel

private theorem partW740k20h20_65 : entry false policyW740k20h20 20 20 86058 85594 5 1999 103289 151133 = true := by
  decide +kernel

private theorem partW740k20h20_67 : entry false policyW740k20h20 20 20 85594 83869 5 1999 103289 127211 = true := by
  decide +kernel

private theorem partW740k20h20_68 : entry false policyW740k20h20 20 20 83869 83035 5 1999 103289 127211 = true := by
  decide +kernel

private theorem partW740k20h20_69 : entry false policyW740k20h20 20 20 83035 82673 5 1999 103289 127211 = true := by
  decide +kernel

private theorem partW740k20h20_71 : entry false policyW740k20h20 20 20 82673 81386 5 1999 103289 115250 = true := by
  decide +kernel

private theorem partW740k20h20_72 : entry false policyW740k20h20 20 20 81386 79022 5 1248925 103289 115250 = true := by
  decide +kernel

private theorem partW740k20h20_73 : entry false policyW740k20h20 20 20 79022 77551 5 1191725 103289 115250 = true := by
  decide +kernel

private theorem partW740k20h20_74 : entry false policyW740k20h20 20 20 77551 76672 5 1165872 103289 115250 = true := by
  decide +kernel

private theorem partW740k20h20_75 : entry false policyW740k20h20 20 20 76672 75361 5 1152204 103289 115250 = true := by
  decide +kernel

private theorem partW740k20h20_76 : entry false policyW740k20h20 20 20 75361 73402 5 1133574 103289 115250 = true := by
  decide +kernel

private theorem partW740k20h20_77 : entry false policyW740k20h20 20 20 73402 70433 5 1108630 103289 115250 = true := by
  decide +kernel

private theorem partW740k20h20_78 : entry false policyW740k20h20 20 20 70433 65935 5 1075434 103289 115250 = true := by
  decide +kernel

private theorem partW740k20h20_79 : entry false policyW740k20h20 20 20 65935 58869 5 1032096 103289 115250 = true := by
  decide +kernel

private theorem partW740k20h20_80 : entry false policyW740k20h20 20 20 58869 47610 5 973318 103289 115250 = true := by
  decide +kernel

private theorem chainW740k20h20_81 : ChainAt false policyW740k20h20 20 20 47610 103289 115250 :=
  ChainAt.close (by decide +kernel : min 115250 (Maple.exteriorCost 47610) < 103289)

private theorem chainW740k20h20_73 : ChainAt false policyW740k20h20 20 20 79022 103289 115250 :=
  ChainAt.cons partW740k20h20_73 (ChainAt.cons partW740k20h20_74 (ChainAt.cons partW740k20h20_75 (ChainAt.cons partW740k20h20_76 (ChainAt.cons partW740k20h20_77 (ChainAt.cons partW740k20h20_78 (ChainAt.cons partW740k20h20_79 (ChainAt.cons partW740k20h20_80 (chainW740k20h20_81))))))))

private theorem partW740k20h20_82 : entry false policyW740k20h20 20 20 82673 81701 5 1999 115250 127211 = true := by
  decide +kernel

private theorem partW740k20h20_83 : entry false policyW740k20h20 20 20 81701 79531 5 1259965 115250 127211 = true := by
  decide +kernel

private theorem partW740k20h20_84 : entry false policyW740k20h20 20 20 79531 78118 5 1201875 115250 127211 = true := by
  decide +kernel

private theorem partW740k20h20_85 : entry false policyW740k20h20 20 20 78118 77221 5 1175327 115250 127211 = true := by
  decide +kernel

private theorem partW740k20h20_86 : entry false policyW740k20h20 20 20 77221 76359 5 1160612 115250 127211 = true := by
  decide +kernel

private theorem partW740k20h20_87 : entry false policyW740k20h20 20 20 76359 75036 5 1147584 115250 127211 = true := by
  decide +kernel

private theorem partW740k20h20_88 : entry false policyW740k20h20 20 20 75036 73021 5 1129222 115250 127211 = true := by
  decide +kernel

private theorem partW740k20h20_89 : entry false policyW740k20h20 20 20 73021 69877 5 1104098 115250 127211 = true := by
  decide +kernel

private theorem partW740k20h20_90 : entry false policyW740k20h20 20 20 69877 64976 5 1069686 115250 127211 = true := by
  decide +kernel

private theorem partW740k20h20_91 : entry false policyW740k20h20 20 20 64976 56961 5 1023646 115250 127211 = true := by
  decide +kernel

private theorem partW740k20h20_92 : entry false policyW740k20h20 20 20 56961 42728 5 957462 115250 127211 = true := by
  decide +kernel

private theorem chainW740k20h20_93 : ChainAt false policyW740k20h20 20 20 42728 115250 127211 :=
  ChainAt.close (by decide +kernel : min 127211 (Maple.exteriorCost 42728) < 115250)

private theorem chainW740k20h20_84 : ChainAt false policyW740k20h20 20 20 79531 115250 127211 :=
  ChainAt.cons partW740k20h20_84 (ChainAt.cons partW740k20h20_85 (ChainAt.cons partW740k20h20_86 (ChainAt.cons partW740k20h20_87 (ChainAt.cons partW740k20h20_88 (ChainAt.cons partW740k20h20_89 (ChainAt.cons partW740k20h20_90 (ChainAt.cons partW740k20h20_91 (ChainAt.cons partW740k20h20_92 (chainW740k20h20_93)))))))))

private theorem chainW740k20h20_70 : ChainAt false policyW740k20h20 20 20 82673 103289 127211 :=
  ChainAt.split (mid:=115250) (ChainAt.cons partW740k20h20_71 (ChainAt.cons partW740k20h20_72 (chainW740k20h20_73))) (ChainAt.cons partW740k20h20_82 (ChainAt.cons partW740k20h20_83 (chainW740k20h20_84)))

private theorem partW740k20h20_94 : entry false policyW740k20h20 20 20 85594 84394 5 1999 127211 151133 = true := by
  decide +kernel

private theorem partW740k20h20_95 : entry false policyW740k20h20 20 20 84394 83728 5 1999 127211 151133 = true := by
  decide +kernel

private theorem partW740k20h20_96 : entry false policyW740k20h20 20 20 83728 83411 5 1999 127211 151133 = true := by
  decide +kernel

private theorem partW740k20h20_98 : entry false policyW740k20h20 20 20 83411 82259 5 1999 127211 139172 = true := by
  decide +kernel

private theorem partW740k20h20_99 : entry false policyW740k20h20 20 20 82259 80074 5 1285767 127211 139172 = true := by
  decide +kernel

private theorem partW740k20h20_100 : entry false policyW740k20h20 20 20 80074 78621 5 1213669 127211 139172 = true := by
  decide +kernel

private theorem partW740k20h20_101 : entry false policyW740k20h20 20 20 78621 77745 5 1184225 127211 139172 = true := by
  decide +kernel

private theorem partW740k20h20_102 : entry false policyW740k20h20 20 20 77745 77147 5 1169045 127211 139172 = true := by
  decide +kernel

private theorem partW740k20h20_103 : entry false policyW740k20h20 20 20 77147 76404 5 1159454 127211 139172 = true := by
  decide +kernel

private theorem partW740k20h20_104 : entry false policyW740k20h20 20 20 76404 75203 5 1148240 127211 139172 = true := by
  decide +kernel

private theorem partW740k20h20_105 : entry false policyW740k20h20 20 20 75203 73320 5 1131446 127211 139172 = true := by
  decide +kernel

private theorem partW740k20h20_106 : entry false policyW740k20h20 20 20 73320 70153 5 1107646 127211 139172 = true := by
  decide +kernel

private theorem partW740k20h20_107 : entry false policyW740k20h20 20 20 70153 65073 5 1072524 127211 139172 = true := by
  decide +kernel

private theorem partW740k20h20_108 : entry false policyW740k20h20 20 20 65073 56402 5 1024490 127211 139172 = true := by
  decide +kernel

private theorem chainW740k20h20_109 : ChainAt false policyW740k20h20 20 20 56402 127211 139172 :=
  ChainAt.close (by decide +kernel : min 139172 (Maple.exteriorCost 56402) < 127211)

private theorem chainW740k20h20_100 : ChainAt false policyW740k20h20 20 20 80074 127211 139172 :=
  ChainAt.cons partW740k20h20_100 (ChainAt.cons partW740k20h20_101 (ChainAt.cons partW740k20h20_102 (ChainAt.cons partW740k20h20_103 (ChainAt.cons partW740k20h20_104 (ChainAt.cons partW740k20h20_105 (ChainAt.cons partW740k20h20_106 (ChainAt.cons partW740k20h20_107 (ChainAt.cons partW740k20h20_108 (chainW740k20h20_109)))))))))

private theorem partW740k20h20_110 : entry false policyW740k20h20 20 20 83411 82279 5 1999 139172 151133 = true := by
  decide +kernel

private theorem partW740k20h20_111 : entry false policyW740k20h20 20 20 82279 80054 5 1286973 139172 151133 = true := by
  decide +kernel

private theorem partW740k20h20_112 : entry false policyW740k20h20 20 20 80054 78528 5 1213215 139172 151133 = true := by
  decide +kernel

private theorem partW740k20h20_113 : entry false policyW740k20h20 20 20 78528 77508 5 1182539 139172 151133 = true := by
  decide +kernel

private theorem partW740k20h20_114 : entry false policyW740k20h20 20 20 77508 76824 5 1165179 139172 151133 = true := by
  decide +kernel

private theorem partW740k20h20_115 : entry false policyW740k20h20 20 20 76824 75664 5 1154492 139172 151133 = true := by
  decide +kernel

private theorem partW740k20h20_116 : entry false policyW740k20h20 20 20 75664 73843 5 1137720 139172 151133 = true := by
  decide +kernel

private theorem partW740k20h20_117 : entry false policyW740k20h20 20 20 73843 70530 5 1113994 139172 151133 = true := by
  decide +kernel

private theorem partW740k20h20_118 : entry false policyW740k20h20 20 20 70530 65004 5 1076450 139172 151133 = true := by
  decide +kernel

private theorem partW740k20h20_119 : entry false policyW740k20h20 20 20 65004 53932 5 1023890 139172 151133 = true := by
  decide +kernel

private theorem chainW740k20h20_120 : ChainAt false policyW740k20h20 20 20 53932 139172 151133 :=
  ChainAt.close (by decide +kernel : min 151133 (Maple.exteriorCost 53932) < 139172)

private theorem chainW740k20h20_112 : ChainAt false policyW740k20h20 20 20 80054 139172 151133 :=
  ChainAt.cons partW740k20h20_112 (ChainAt.cons partW740k20h20_113 (ChainAt.cons partW740k20h20_114 (ChainAt.cons partW740k20h20_115 (ChainAt.cons partW740k20h20_116 (ChainAt.cons partW740k20h20_117 (ChainAt.cons partW740k20h20_118 (ChainAt.cons partW740k20h20_119 (chainW740k20h20_120))))))))

private theorem chainW740k20h20_97 : ChainAt false policyW740k20h20 20 20 83411 127211 151133 :=
  ChainAt.split (mid:=139172) (ChainAt.cons partW740k20h20_98 (ChainAt.cons partW740k20h20_99 (chainW740k20h20_100))) (ChainAt.cons partW740k20h20_110 (ChainAt.cons partW740k20h20_111 (chainW740k20h20_112)))

private theorem chainW740k20h20_66 : ChainAt false policyW740k20h20 20 20 85594 103289 151133 :=
  ChainAt.split (mid:=127211) (ChainAt.cons partW740k20h20_67 (ChainAt.cons partW740k20h20_68 (ChainAt.cons partW740k20h20_69 (chainW740k20h20_70)))) (ChainAt.cons partW740k20h20_94 (ChainAt.cons partW740k20h20_95 (ChainAt.cons partW740k20h20_96 (chainW740k20h20_97))))

private theorem partW740k20h20_121 : entry false policyW740k20h20 20 20 89590 87754 5 1999 151133 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_122 : entry false policyW740k20h20 20 20 87754 86597 5 1999 151133 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_123 : entry false policyW740k20h20 20 20 86597 85784 5 1999 151133 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_124 : entry false policyW740k20h20 20 20 85784 85246 5 1999 151133 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_125 : entry false policyW740k20h20 20 20 85246 84752 5 1999 151133 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_126 : entry false policyW740k20h20 20 20 84752 84391 5 1999 151133 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_127 : entry false policyW740k20h20 20 20 84391 84161 5 1999 151133 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_129 : entry false policyW740k20h20 20 20 84161 82988 5 1999 151133 168333 = true := by
  decide +kernel

private theorem partW740k20h20_130 : entry false policyW740k20h20 20 20 82988 82337 5 1999 151133 168333 = true := by
  decide +kernel

private theorem partW740k20h20_131 : entry false policyW740k20h20 20 20 82337 80234 5 1290683 151133 168333 = true := by
  decide +kernel

private theorem partW740k20h20_132 : entry false policyW740k20h20 20 20 80234 78637 5 1217379 151133 168333 = true := by
  decide +kernel

private theorem partW740k20h20_133 : entry false policyW740k20h20 20 20 78637 77472 5 1184517 151133 168333 = true := by
  decide +kernel

private theorem partW740k20h20_134 : entry false policyW740k20h20 20 20 77472 76584 5 1164599 151133 168333 = true := by
  decide +kernel

private theorem partW740k20h20_135 : entry false policyW740k20h20 20 20 76584 74910 5 1150894 151133 168333 = true := by
  decide +kernel

private theorem partW740k20h20_136 : entry false policyW740k20h20 20 20 74910 71890 5 1127560 151133 168333 = true := by
  decide +kernel

private theorem partW740k20h20_137 : entry false policyW740k20h20 20 20 71890 65633 5 1091148 151133 168333 = true := by
  decide +kernel

private theorem chainW740k20h20_138 : ChainAt false policyW740k20h20 20 20 65633 151133 168333 :=
  ChainAt.close (by decide +kernel : min 168333 (Maple.exteriorCost 65633) < 151133)

private theorem chainW740k20h20_131 : ChainAt false policyW740k20h20 20 20 82337 151133 168333 :=
  ChainAt.cons partW740k20h20_131 (ChainAt.cons partW740k20h20_132 (ChainAt.cons partW740k20h20_133 (ChainAt.cons partW740k20h20_134 (ChainAt.cons partW740k20h20_135 (ChainAt.cons partW740k20h20_136 (ChainAt.cons partW740k20h20_137 (chainW740k20h20_138)))))))

private theorem partW740k20h20_139 : entry false policyW740k20h20 20 20 84161 82121 5 1999 168333 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_140 : entry false policyW740k20h20 20 20 82121 78577 5 1278187 168333 1000000 = true := by
  decide +kernel

private theorem partW740k20h20_141 : entry false policyW740k20h20 20 20 78577 74587 5 1183425 168333 1000000 = true := by
  decide +kernel

private theorem chainW740k20h20_142 : ChainAt false policyW740k20h20 20 20 74587 168333 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 74587) < 168333)

private theorem chainW740k20h20_141 : ChainAt false policyW740k20h20 20 20 78577 168333 1000000 :=
  ChainAt.cons partW740k20h20_141 (chainW740k20h20_142)

private theorem chainW740k20h20_128 : ChainAt false policyW740k20h20 20 20 84161 151133 1000000 :=
  ChainAt.split (mid:=168333) (ChainAt.cons partW740k20h20_129 (ChainAt.cons partW740k20h20_130 (chainW740k20h20_131))) (ChainAt.cons partW740k20h20_139 (ChainAt.cons partW740k20h20_140 (chainW740k20h20_141)))

private theorem chainW740k20h20_62 : ChainAt false policyW740k20h20 20 20 89590 103289 1000000 :=
  ChainAt.split (mid:=151133) (ChainAt.cons partW740k20h20_63 (ChainAt.cons partW740k20h20_64 (ChainAt.cons partW740k20h20_65 (chainW740k20h20_66)))) (ChainAt.cons partW740k20h20_121 (ChainAt.cons partW740k20h20_122 (ChainAt.cons partW740k20h20_123 (ChainAt.cons partW740k20h20_124 (ChainAt.cons partW740k20h20_125 (ChainAt.cons partW740k20h20_126 (ChainAt.cons partW740k20h20_127 (chainW740k20h20_128))))))))

private theorem chainW740k20h20_59 : ChainAt false policyW740k20h20 20 20 90812 103289 1000000 :=
  ChainAt.cons partW740k20h20_59 (ChainAt.cons partW740k20h20_60 (ChainAt.cons partW740k20h20_61 (chainW740k20h20_62)))

private theorem chainW740k20h20_10 : ChainAt false policyW740k20h20 20 20 92620 0 1000000 :=
  ChainAt.split (mid:=103289) (ChainAt.cons partW740k20h20_11 (ChainAt.cons partW740k20h20_12 (chainW740k20h20_13))) (ChainAt.cons partW740k20h20_57 (ChainAt.cons partW740k20h20_58 (chainW740k20h20_59)))

private theorem coverW740k20h20 : Covers false policyW740k20h20 20 20 :=
  ChainAt.cons partW740k20h20_0 (ChainAt.cons partW740k20h20_1 (ChainAt.cons partW740k20h20_2 (ChainAt.cons partW740k20h20_3 (ChainAt.cons partW740k20h20_4 (ChainAt.cons partW740k20h20_5 (ChainAt.cons partW740k20h20_6 (ChainAt.cons partW740k20h20_7 (ChainAt.cons partW740k20h20_8 (ChainAt.cons partW740k20h20_9 (chainW740k20h20_10))))))))))

theorem rangeW740k20h20 : Section false 740 743 20 20 :=
  section_of (p:=9135) (u:=99017) (P:=43888) coverW740k20h20 tollW740k20h20 gainW740k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
