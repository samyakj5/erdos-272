module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 692 to 693, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL692k19h19 : Mid.Policy := ⟨692, 693, 8, 5, 9536, 102537, false⟩

private theorem gainL692k19h19 : WorstPoint.Gram.checkGain true 18 47291 692 2 = true := by
  decide +kernel

private theorem tollL692k19h19 : WorstPoint.hitToll policyL692k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL692k19h19_0 : entry false policyL692k19h19 19 19 254000 144176 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_1 : entry false policyL692k19h19 19 19 144176 126088 5 1522023 0 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_2 : entry false policyL692k19h19 19 19 126088 117763 5 1423557 0 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_3 : entry false policyL692k19h19 19 19 117763 106783 5 1375867 0 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_4 : entry false policyL692k19h19 19 19 106783 99445 5 1310309 0 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_5 : entry false policyL692k19h19 19 19 99445 94686 5 1264599 0 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_6 : entry false policyL692k19h19 19 19 94686 91903 5 1234045 0 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_7 : entry false policyL692k19h19 19 19 91903 89979 5 1215823 0 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_8 : entry false policyL692k19h19 19 19 89979 88735 5 1203061 0 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_9 : entry false policyL692k19h19 19 19 88735 87875 5 1194739 0 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_10 : entry false policyL692k19h19 19 19 87875 87341 5 1188951 0 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_11 : entry false policyL692k19h19 19 19 87341 87071 5 1185343 0 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_13 : entry false policyL692k19h19 19 19 87071 81963 5 1183513 0 96356 = true := by
  decide +kernel

private theorem partL692k19h19_14 : entry false policyL692k19h19 19 19 81963 79255 5 1148369 0 96356 = true := by
  decide +kernel

private theorem partL692k19h19_15 : entry false policyL692k19h19 19 19 79255 78076 5 1129293 0 96356 = true := by
  decide +kernel

private theorem partL692k19h19_16 : entry false policyL692k19h19 19 19 78076 77406 5 1120885 0 96356 = true := by
  decide +kernel

private theorem partL692k19h19_17 : entry false policyL692k19h19 19 19 77406 77117 5 1116079 0 96356 = true := by
  decide +kernel

private theorem partL692k19h19_18 : entry false policyL692k19h19 19 19 77117 76811 5 1113999 0 96356 = true := by
  decide +kernel

private theorem partL692k19h19_20 : entry false policyL692k19h19 19 19 76811 74083 5 1111793 0 48178 = true := by
  decide +kernel

private theorem partL692k19h19_21 : entry false policyL692k19h19 19 19 74083 71113 4 1091928 0 48178 = true := by
  decide +kernel

private theorem partL692k19h19_22 : entry false policyL692k19h19 19 19 71113 66327 4 1069882 0 48178 = true := by
  decide +kernel

private theorem partL692k19h19_23 : entry false policyL692k19h19 19 19 66327 58817 4 1033362 0 48178 = true := by
  decide +kernel

private theorem partL692k19h19_24 : entry false policyL692k19h19 19 19 58817 46789 4 973290 0 48178 = true := by
  decide +kernel

private theorem partL692k19h19_25 : entry false policyL692k19h19 19 19 46789 27103 4 868432 0 48178 = true := by
  decide +kernel

private theorem partL692k19h19_26 : entry false policyL692k19h19 19 19 27103 0 3 661720 0 48178 = true := by
  decide +kernel

private theorem partL692k19h19_27 : entry false policyL692k19h19 19 19 76811 76163 5 1111793 48178 96356 = true := by
  decide +kernel

private theorem partL692k19h19_28 : entry false policyL692k19h19 19 19 76163 75837 5 1107107 48178 96356 = true := by
  decide +kernel

private theorem partL692k19h19_29 : entry false policyL692k19h19 19 19 75837 75581 5 1104743 48178 96356 = true := by
  decide +kernel

private theorem partL692k19h19_31 : entry false policyL692k19h19 19 19 75581 73856 5 1102881 48178 72267 = true := by
  decide +kernel

private theorem partL692k19h19_32 : entry false policyL692k19h19 19 19 73856 71442 4 1090260 48178 72267 = true := by
  decide +kernel

private theorem partL692k19h19_33 : entry false policyL692k19h19 19 19 71442 67580 4 1072346 48178 72267 = true := by
  decide +kernel

private theorem partL692k19h19_34 : entry false policyL692k19h19 19 19 67580 61575 4 1043048 48178 72267 = true := by
  decide +kernel

private theorem partL692k19h19_35 : entry false policyL692k19h19 19 19 61575 52096 4 995774 48178 72267 = true := by
  decide +kernel

private theorem partL692k19h19_36 : entry false policyL692k19h19 19 19 52096 36946 4 916182 48178 72267 = true := by
  decide +kernel

private theorem partL692k19h19_37 : entry false policyL692k19h19 19 19 36946 11687 4 772054 48178 72267 = true := by
  decide +kernel

private theorem chainL692k19h19_38 : ChainAt false policyL692k19h19 19 19 11687 48178 72267 :=
  ChainAt.close (by decide +kernel : min 72267 (Maple.exteriorCost 11687) < 48178)

private theorem chainL692k19h19_34 : ChainAt false policyL692k19h19 19 19 67580 48178 72267 :=
  ChainAt.cons partL692k19h19_34 (ChainAt.cons partL692k19h19_35 (ChainAt.cons partL692k19h19_36 (ChainAt.cons partL692k19h19_37 (chainL692k19h19_38))))

private theorem partL692k19h19_39 : entry false policyL692k19h19 19 19 75581 74702 5 1102881 72267 96356 = true := by
  decide +kernel

private theorem partL692k19h19_40 : entry false policyL692k19h19 19 19 74702 73671 4 1096468 72267 96356 = true := by
  decide +kernel

private theorem partL692k19h19_41 : entry false policyL692k19h19 19 19 73671 72026 4 1088898 72267 96356 = true := by
  decide +kernel

private theorem partL692k19h19_42 : entry false policyL692k19h19 19 19 72026 69433 4 1076708 72267 96356 = true := by
  decide +kernel

private theorem partL692k19h19_43 : entry false policyL692k19h19 19 19 69433 65340 4 1057206 72267 96356 = true := by
  decide +kernel

private theorem partL692k19h19_44 : entry false policyL692k19h19 19 19 65340 58970 4 1025668 72267 96356 = true := by
  decide +kernel

private theorem partL692k19h19_45 : entry false policyL692k19h19 19 19 58970 48935 4 974550 72267 96356 = true := by
  decide +kernel

private theorem partL692k19h19_46 : entry false policyL692k19h19 19 19 48935 32706 4 888052 72267 96356 = true := by
  decide +kernel

private theorem chainL692k19h19_47 : ChainAt false policyL692k19h19 19 19 32706 72267 96356 :=
  ChainAt.close (by decide +kernel : min 96356 (Maple.exteriorCost 32706) < 72267)

private theorem chainL692k19h19_42 : ChainAt false policyL692k19h19 19 19 72026 72267 96356 :=
  ChainAt.cons partL692k19h19_42 (ChainAt.cons partL692k19h19_43 (ChainAt.cons partL692k19h19_44 (ChainAt.cons partL692k19h19_45 (ChainAt.cons partL692k19h19_46 (chainL692k19h19_47)))))

private theorem chainL692k19h19_30 : ChainAt false policyL692k19h19 19 19 75581 48178 96356 :=
  ChainAt.split (mid:=72267) (ChainAt.cons partL692k19h19_31 (ChainAt.cons partL692k19h19_32 (ChainAt.cons partL692k19h19_33 (chainL692k19h19_34)))) (ChainAt.cons partL692k19h19_39 (ChainAt.cons partL692k19h19_40 (ChainAt.cons partL692k19h19_41 (chainL692k19h19_42))))

private theorem chainL692k19h19_19 : ChainAt false policyL692k19h19 19 19 76811 0 96356 :=
  ChainAt.split (mid:=48178) (ChainAt.cons partL692k19h19_20 (ChainAt.cons partL692k19h19_21 (ChainAt.cons partL692k19h19_22 (ChainAt.cons partL692k19h19_23 (ChainAt.cons partL692k19h19_24 (ChainAt.cons partL692k19h19_25 (ChainAt.endAt partL692k19h19_26))))))) (ChainAt.cons partL692k19h19_27 (ChainAt.cons partL692k19h19_28 (ChainAt.cons partL692k19h19_29 (chainL692k19h19_30))))

private theorem chainL692k19h19_13 : ChainAt false policyL692k19h19 19 19 87071 0 96356 :=
  ChainAt.cons partL692k19h19_13 (ChainAt.cons partL692k19h19_14 (ChainAt.cons partL692k19h19_15 (ChainAt.cons partL692k19h19_16 (ChainAt.cons partL692k19h19_17 (ChainAt.cons partL692k19h19_18 (chainL692k19h19_19))))))

private theorem partL692k19h19_48 : entry false policyL692k19h19 19 19 87071 85778 5 1183513 96356 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_49 : entry false policyL692k19h19 19 19 85778 84948 5 1174717 96356 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_50 : entry false policyL692k19h19 19 19 84948 84236 5 1169035 96356 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_51 : entry false policyL692k19h19 19 19 84236 83821 5 1164139 96356 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_52 : entry false policyL692k19h19 19 19 83821 83528 5 1161277 96356 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_54 : entry false policyL692k19h19 19 19 83528 81093 5 1159251 96356 140168 = true := by
  decide +kernel

private theorem partL692k19h19_55 : entry false policyL692k19h19 19 19 81093 79760 5 1142275 96356 140168 = true := by
  decide +kernel

private theorem partL692k19h19_56 : entry false policyL692k19h19 19 19 79760 79089 5 1132875 96356 140168 = true := by
  decide +kernel

private theorem partL692k19h19_57 : entry false policyL692k19h19 19 19 79089 78766 5 1128113 96356 140168 = true := by
  decide +kernel

private theorem partL692k19h19_58 : entry false policyL692k19h19 19 19 78766 78497 5 1125813 96356 140168 = true := by
  decide +kernel

private theorem partL692k19h19_60 : entry false policyL692k19h19 19 19 78497 76892 5 1123895 96356 118262 = true := by
  decide +kernel

private theorem partL692k19h19_61 : entry false policyL692k19h19 19 19 76892 75990 5 1112379 96356 118262 = true := by
  decide +kernel

private theorem partL692k19h19_62 : entry false policyL692k19h19 19 19 75990 75382 5 1105853 96356 118262 = true := by
  decide +kernel

private theorem partL692k19h19_63 : entry false policyL692k19h19 19 19 75382 74995 5 1101433 96356 118262 = true := by
  decide +kernel

private theorem partL692k19h19_64 : entry false policyL692k19h19 19 19 74995 74701 4 1098610 96356 118262 = true := by
  decide +kernel

private theorem partL692k19h19_65 : entry false policyL692k19h19 19 19 74701 74262 4 1096460 96356 118262 = true := by
  decide +kernel

private theorem partL692k19h19_66 : entry false policyL692k19h19 19 19 74262 73464 4 1093244 96356 118262 = true := by
  decide +kernel

private theorem partL692k19h19_67 : entry false policyL692k19h19 19 19 73464 72256 4 1087370 96356 118262 = true := by
  decide +kernel

private theorem partL692k19h19_68 : entry false policyL692k19h19 19 19 72256 70336 4 1078420 96356 118262 = true := by
  decide +kernel

private theorem partL692k19h19_69 : entry false policyL692k19h19 19 19 70336 67292 4 1064038 96356 118262 = true := by
  decide +kernel

private theorem partL692k19h19_70 : entry false policyL692k19h19 19 19 67292 62561 4 1040830 96356 118262 = true := by
  decide +kernel

private theorem partL692k19h19_71 : entry false policyL692k19h19 19 19 62561 55050 4 1003688 96356 118262 = true := by
  decide +kernel

private theorem partL692k19h19_72 : entry false policyL692k19h19 19 19 55050 42664 4 941710 96356 118262 = true := by
  decide +kernel

private theorem chainL692k19h19_73 : ChainAt false policyL692k19h19 19 19 42664 96356 118262 :=
  ChainAt.close (by decide +kernel : min 118262 (Maple.exteriorCost 42664) < 96356)

private theorem chainL692k19h19_62 : ChainAt false policyL692k19h19 19 19 75990 96356 118262 :=
  ChainAt.cons partL692k19h19_62 (ChainAt.cons partL692k19h19_63 (ChainAt.cons partL692k19h19_64 (ChainAt.cons partL692k19h19_65 (ChainAt.cons partL692k19h19_66 (ChainAt.cons partL692k19h19_67 (ChainAt.cons partL692k19h19_68 (ChainAt.cons partL692k19h19_69 (ChainAt.cons partL692k19h19_70 (ChainAt.cons partL692k19h19_71 (ChainAt.cons partL692k19h19_72 (chainL692k19h19_73)))))))))))

private theorem partL692k19h19_74 : entry false policyL692k19h19 19 19 78497 77215 5 1123895 118262 140168 = true := by
  decide +kernel

private theorem partL692k19h19_75 : entry false policyL692k19h19 19 19 77215 76336 5 1114705 118262 140168 = true := by
  decide +kernel

private theorem partL692k19h19_76 : entry false policyL692k19h19 19 19 76336 75866 5 1108361 118262 140168 = true := by
  decide +kernel

private theorem partL692k19h19_77 : entry false policyL692k19h19 19 19 75866 75450 5 1104953 118262 140168 = true := by
  decide +kernel

private theorem partL692k19h19_78 : entry false policyL692k19h19 19 19 75450 75151 5 1101929 118262 140168 = true := by
  decide +kernel

private theorem partL692k19h19_80 : entry false policyL692k19h19 19 19 75151 73937 5 1099749 118262 129215 = true := by
  decide +kernel

private theorem partL692k19h19_81 : entry false policyL692k19h19 19 19 73937 72505 4 1090856 118262 129215 = true := by
  decide +kernel

private theorem partL692k19h19_82 : entry false policyL692k19h19 19 19 72505 70229 4 1080272 118262 129215 = true := by
  decide +kernel

private theorem partL692k19h19_83 : entry false policyL692k19h19 19 19 70229 66608 4 1063232 118262 129215 = true := by
  decide +kernel

private theorem partL692k19h19_84 : entry false policyL692k19h19 19 19 66608 60741 4 1035542 118262 129215 = true := by
  decide +kernel

private theorem partL692k19h19_85 : entry false policyL692k19h19 19 19 60741 51007 4 989028 118262 129215 = true := by
  decide +kernel

private theorem chainL692k19h19_86 : ChainAt false policyL692k19h19 19 19 51007 118262 129215 :=
  ChainAt.close (by decide +kernel : min 129215 (Maple.exteriorCost 51007) < 118262)

private theorem partL692k19h19_87 : entry false policyL692k19h19 19 19 75151 73847 5 1099749 129215 140168 = true := by
  decide +kernel

private theorem partL692k19h19_88 : entry false policyL692k19h19 19 19 73847 72444 4 1090194 129215 140168 = true := by
  decide +kernel

private theorem partL692k19h19_89 : entry false policyL692k19h19 19 19 72444 70150 4 1079818 129215 140168 = true := by
  decide +kernel

private theorem partL692k19h19_90 : entry false policyL692k19h19 19 19 70150 66321 4 1062634 129215 140168 = true := by
  decide +kernel

private theorem partL692k19h19_91 : entry false policyL692k19h19 19 19 66321 59943 4 1033316 129215 140168 = true := by
  decide +kernel

private theorem chainL692k19h19_92 : ChainAt false policyL692k19h19 19 19 59943 129215 140168 :=
  ChainAt.close (by decide +kernel : min 140168 (Maple.exteriorCost 59943) < 129215)

private theorem chainL692k19h19_79 : ChainAt false policyL692k19h19 19 19 75151 118262 140168 :=
  ChainAt.split (mid:=129215) (ChainAt.cons partL692k19h19_80 (ChainAt.cons partL692k19h19_81 (ChainAt.cons partL692k19h19_82 (ChainAt.cons partL692k19h19_83 (ChainAt.cons partL692k19h19_84 (ChainAt.cons partL692k19h19_85 (chainL692k19h19_86))))))) (ChainAt.cons partL692k19h19_87 (ChainAt.cons partL692k19h19_88 (ChainAt.cons partL692k19h19_89 (ChainAt.cons partL692k19h19_90 (ChainAt.cons partL692k19h19_91 (chainL692k19h19_92))))))

private theorem chainL692k19h19_76 : ChainAt false policyL692k19h19 19 19 76336 118262 140168 :=
  ChainAt.cons partL692k19h19_76 (ChainAt.cons partL692k19h19_77 (ChainAt.cons partL692k19h19_78 (chainL692k19h19_79)))

private theorem chainL692k19h19_59 : ChainAt false policyL692k19h19 19 19 78497 96356 140168 :=
  ChainAt.split (mid:=118262) (ChainAt.cons partL692k19h19_60 (ChainAt.cons partL692k19h19_61 (chainL692k19h19_62))) (ChainAt.cons partL692k19h19_74 (ChainAt.cons partL692k19h19_75 (chainL692k19h19_76)))

private theorem partL692k19h19_93 : entry false policyL692k19h19 19 19 83528 81537 5 1159251 140168 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_94 : entry false policyL692k19h19 19 19 81537 79956 5 1145389 140168 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_95 : entry false policyL692k19h19 19 19 79956 78774 5 1134261 140168 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_96 : entry false policyL692k19h19 19 19 78774 77727 5 1125871 140168 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_97 : entry false policyL692k19h19 19 19 77727 76911 5 1118385 140168 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_98 : entry false policyL692k19h19 19 19 76911 76070 5 1112515 140168 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_99 : entry false policyL692k19h19 19 19 76070 75186 5 1106433 140168 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_100 : entry false policyL692k19h19 19 19 75186 74404 5 1100005 140168 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_101 : entry false policyL692k19h19 19 19 74404 73719 5 1094285 140168 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_102 : entry false policyL692k19h19 19 19 73719 72577 5 1089250 140168 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_103 : entry false policyL692k19h19 19 19 72577 70544 5 1080806 140168 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_104 : entry false policyL692k19h19 19 19 70544 66636 5 1065606 140168 1000000 = true := by
  decide +kernel

private theorem partL692k19h19_105 : entry false policyL692k19h19 19 19 66636 58706 5 1035758 140168 1000000 = true := by
  decide +kernel

private theorem chainL692k19h19_106 : ChainAt false policyL692k19h19 19 19 58706 140168 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 58706) < 140168)

private theorem chainL692k19h19_101 : ChainAt false policyL692k19h19 19 19 74404 140168 1000000 :=
  ChainAt.cons partL692k19h19_101 (ChainAt.cons partL692k19h19_102 (ChainAt.cons partL692k19h19_103 (ChainAt.cons partL692k19h19_104 (ChainAt.cons partL692k19h19_105 (chainL692k19h19_106)))))

private theorem chainL692k19h19_53 : ChainAt false policyL692k19h19 19 19 83528 96356 1000000 :=
  ChainAt.split (mid:=140168) (ChainAt.cons partL692k19h19_54 (ChainAt.cons partL692k19h19_55 (ChainAt.cons partL692k19h19_56 (ChainAt.cons partL692k19h19_57 (ChainAt.cons partL692k19h19_58 (chainL692k19h19_59)))))) (ChainAt.cons partL692k19h19_93 (ChainAt.cons partL692k19h19_94 (ChainAt.cons partL692k19h19_95 (ChainAt.cons partL692k19h19_96 (ChainAt.cons partL692k19h19_97 (ChainAt.cons partL692k19h19_98 (ChainAt.cons partL692k19h19_99 (ChainAt.cons partL692k19h19_100 (chainL692k19h19_101)))))))))

private theorem chainL692k19h19_48 : ChainAt false policyL692k19h19 19 19 87071 96356 1000000 :=
  ChainAt.cons partL692k19h19_48 (ChainAt.cons partL692k19h19_49 (ChainAt.cons partL692k19h19_50 (ChainAt.cons partL692k19h19_51 (ChainAt.cons partL692k19h19_52 (chainL692k19h19_53)))))

private theorem chainL692k19h19_12 : ChainAt false policyL692k19h19 19 19 87071 0 1000000 :=
  ChainAt.split (mid:=96356) (chainL692k19h19_13) (chainL692k19h19_48)

private theorem coverL692k19h19 : Covers false policyL692k19h19 19 19 :=
  ChainAt.cons partL692k19h19_0 (ChainAt.cons partL692k19h19_1 (ChainAt.cons partL692k19h19_2 (ChainAt.cons partL692k19h19_3 (ChainAt.cons partL692k19h19_4 (ChainAt.cons partL692k19h19_5 (ChainAt.cons partL692k19h19_6 (ChainAt.cons partL692k19h19_7 (ChainAt.cons partL692k19h19_8 (ChainAt.cons partL692k19h19_9 (ChainAt.cons partL692k19h19_10 (ChainAt.cons partL692k19h19_11 (chainL692k19h19_12))))))))))))

theorem rangeL692k19h19 : Section 692 693 19 19 :=
  section_of (p:=9536) (u:=102537) (P:=47291) coverL692k19h19 tollL692k19h19 gainL692k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
