module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 694 to 696, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL694k19h19 : Mid.Policy := ⟨694, 696, 8, 5, 9507, 102377, false⟩

private theorem gainL694k19h19 : WorstPoint.Gram.checkGain true 18 47044 694 3 = true := by
  decide +kernel

private theorem tollL694k19h19 : WorstPoint.hitToll policyL694k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL694k19h19_0 : entry false policyL694k19h19 19 19 254000 144079 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_1 : entry false policyL694k19h19 19 19 144079 125980 5 1521511 0 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_2 : entry false policyL694k19h19 19 19 125980 117700 5 1422949 0 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_3 : entry false policyL694k19h19 19 19 117700 106675 5 1375499 0 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_4 : entry false policyL694k19h19 19 19 106675 99426 5 1309647 0 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_5 : entry false policyL694k19h19 19 19 99426 94541 5 1264477 0 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_6 : entry false policyL694k19h19 19 19 94541 91708 5 1233103 0 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_7 : entry false policyL694k19h19 19 19 91708 89759 5 1214535 0 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_8 : entry false policyL694k19h19 19 19 89759 88492 5 1201595 0 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_9 : entry false policyL694k19h19 19 19 88492 87603 5 1193107 0 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_10 : entry false policyL694k19h19 19 19 87603 87073 5 1187115 0 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_11 : entry false policyL694k19h19 19 19 87073 86795 5 1183527 0 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_13 : entry false policyL694k19h19 19 19 86795 81704 5 1181641 0 96014 = true := by
  decide +kernel

private theorem partL694k19h19_14 : entry false policyL694k19h19 19 19 81704 78995 5 1146559 0 96014 = true := by
  decide +kernel

private theorem partL694k19h19_15 : entry false policyL694k19h19 19 19 78995 77821 5 1127443 0 96014 = true := by
  decide +kernel

private theorem partL694k19h19_16 : entry false policyL694k19h19 19 19 77821 77153 5 1119059 0 96014 = true := by
  decide +kernel

private theorem partL694k19h19_17 : entry false policyL694k19h19 19 19 77153 76862 5 1114259 0 96014 = true := by
  decide +kernel

private theorem partL694k19h19_18 : entry false policyL694k19h19 19 19 76862 76554 5 1112161 0 96014 = true := by
  decide +kernel

private theorem partL694k19h19_20 : entry false policyL694k19h19 19 19 76554 73866 5 1109937 0 48007 = true := by
  decide +kernel

private theorem partL694k19h19_21 : entry false policyL694k19h19 19 19 73866 71139 4 1090334 0 48007 = true := by
  decide +kernel

private theorem partL694k19h19_22 : entry false policyL694k19h19 19 19 71139 66705 4 1070076 0 48007 = true := by
  decide +kernel

private theorem partL694k19h19_23 : entry false policyL694k19h19 19 19 66705 59740 4 1036294 0 48007 = true := by
  decide +kernel

private theorem partL694k19h19_24 : entry false policyL694k19h19 19 19 59740 48572 4 980872 0 48007 = true := by
  decide +kernel

private theorem partL694k19h19_25 : entry false policyL694k19h19 19 19 48572 30400 4 884764 0 48007 = true := by
  decide +kernel

private theorem partL694k19h19_26 : entry false policyL694k19h19 19 19 30400 0 4 700624 0 48007 = true := by
  decide +kernel

private theorem partL694k19h19_27 : entry false policyL694k19h19 19 19 76554 75909 5 1109937 48007 96014 = true := by
  decide +kernel

private theorem partL694k19h19_28 : entry false policyL694k19h19 19 19 75909 75578 5 1105265 48007 96014 = true := by
  decide +kernel

private theorem partL694k19h19_29 : entry false policyL694k19h19 19 19 75578 75334 5 1102861 48007 96014 = true := by
  decide +kernel

private theorem partL694k19h19_31 : entry false policyL694k19h19 19 19 75334 73617 5 1101083 48007 72010 = true := by
  decide +kernel

private theorem partL694k19h19_32 : entry false policyL694k19h19 19 19 73617 71416 4 1088500 48007 72010 = true := by
  decide +kernel

private theorem partL694k19h19_33 : entry false policyL694k19h19 19 19 71416 67866 4 1072152 48007 72010 = true := by
  decide +kernel

private theorem partL694k19h19_34 : entry false policyL694k19h19 19 19 67866 62328 4 1045246 48007 72010 = true := by
  decide +kernel

private theorem partL694k19h19_35 : entry false policyL694k19h19 19 19 62328 53569 4 1001824 48007 72010 = true := by
  decide +kernel

private theorem partL694k19h19_36 : entry false policyL694k19h19 19 19 53569 39539 4 929000 48007 72010 = true := by
  decide +kernel

private theorem partL694k19h19_37 : entry false policyL694k19h19 19 19 39539 16273 4 798578 48007 72010 = true := by
  decide +kernel

private theorem chainL694k19h19_38 : ChainAt false policyL694k19h19 19 19 16273 48007 72010 :=
  ChainAt.close (by decide +kernel : min 72010 (Maple.exteriorCost 16273) < 48007)

private theorem chainL694k19h19_34 : ChainAt false policyL694k19h19 19 19 67866 48007 72010 :=
  ChainAt.cons partL694k19h19_34 (ChainAt.cons partL694k19h19_35 (ChainAt.cons partL694k19h19_36 (ChainAt.cons partL694k19h19_37 (chainL694k19h19_38))))

private theorem partL694k19h19_39 : entry false policyL694k19h19 19 19 75334 74460 5 1101083 72010 96014 = true := by
  decide +kernel

private theorem partL694k19h19_40 : entry false policyL694k19h19 19 19 74460 73630 4 1094696 72010 96014 = true := by
  decide +kernel

private theorem partL694k19h19_41 : entry false policyL694k19h19 19 19 73630 72284 4 1088594 72010 96014 = true := by
  decide +kernel

private theorem partL694k19h19_42 : entry false policyL694k19h19 19 19 72284 70143 4 1078628 72010 96014 = true := by
  decide +kernel

private theorem partL694k19h19_43 : entry false policyL694k19h19 19 19 70143 66783 4 1062582 72010 96014 = true := by
  decide +kernel

private theorem partL694k19h19_44 : entry false policyL694k19h19 19 19 66783 61517 4 1036898 72010 96014 = true := by
  decide +kernel

private theorem partL694k19h19_45 : entry false policyL694k19h19 19 19 61517 53256 4 995306 72010 96014 = true := by
  decide +kernel

private theorem partL694k19h19_46 : entry false policyL694k19h19 19 19 53256 39982 4 926292 72010 96014 = true := by
  decide +kernel

private theorem partL694k19h19_47 : entry false policyL694k19h19 19 19 39982 16095 4 803020 72010 96014 = true := by
  decide +kernel

private theorem chainL694k19h19_48 : ChainAt false policyL694k19h19 19 19 16095 72010 96014 :=
  ChainAt.close (by decide +kernel : min 96014 (Maple.exteriorCost 16095) < 72010)

private theorem chainL694k19h19_42 : ChainAt false policyL694k19h19 19 19 72284 72010 96014 :=
  ChainAt.cons partL694k19h19_42 (ChainAt.cons partL694k19h19_43 (ChainAt.cons partL694k19h19_44 (ChainAt.cons partL694k19h19_45 (ChainAt.cons partL694k19h19_46 (ChainAt.cons partL694k19h19_47 (chainL694k19h19_48))))))

private theorem chainL694k19h19_30 : ChainAt false policyL694k19h19 19 19 75334 48007 96014 :=
  ChainAt.split (mid:=72010) (ChainAt.cons partL694k19h19_31 (ChainAt.cons partL694k19h19_32 (ChainAt.cons partL694k19h19_33 (chainL694k19h19_34)))) (ChainAt.cons partL694k19h19_39 (ChainAt.cons partL694k19h19_40 (ChainAt.cons partL694k19h19_41 (chainL694k19h19_42))))

private theorem chainL694k19h19_19 : ChainAt false policyL694k19h19 19 19 76554 0 96014 :=
  ChainAt.split (mid:=48007) (ChainAt.cons partL694k19h19_20 (ChainAt.cons partL694k19h19_21 (ChainAt.cons partL694k19h19_22 (ChainAt.cons partL694k19h19_23 (ChainAt.cons partL694k19h19_24 (ChainAt.cons partL694k19h19_25 (ChainAt.endAt partL694k19h19_26))))))) (ChainAt.cons partL694k19h19_27 (ChainAt.cons partL694k19h19_28 (ChainAt.cons partL694k19h19_29 (chainL694k19h19_30))))

private theorem chainL694k19h19_13 : ChainAt false policyL694k19h19 19 19 86795 0 96014 :=
  ChainAt.cons partL694k19h19_13 (ChainAt.cons partL694k19h19_14 (ChainAt.cons partL694k19h19_15 (ChainAt.cons partL694k19h19_16 (ChainAt.cons partL694k19h19_17 (ChainAt.cons partL694k19h19_18 (chainL694k19h19_19))))))

private theorem partL694k19h19_49 : entry false policyL694k19h19 19 19 86795 85484 5 1181641 96014 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_50 : entry false policyL694k19h19 19 19 85484 84657 5 1172707 96014 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_51 : entry false policyL694k19h19 19 19 84657 83971 5 1167037 96014 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_52 : entry false policyL694k19h19 19 19 83971 83560 5 1162313 96014 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_53 : entry false policyL694k19h19 19 19 83560 83297 5 1159471 96014 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_55 : entry false policyL694k19h19 19 19 83297 80841 5 1157651 96014 139714 = true := by
  decide +kernel

private theorem partL694k19h19_56 : entry false policyL694k19h19 19 19 80841 79494 5 1140505 96014 139714 = true := by
  decide +kernel

private theorem partL694k19h19_57 : entry false policyL694k19h19 19 19 79494 78826 5 1130989 96014 139714 = true := by
  decide +kernel

private theorem partL694k19h19_58 : entry false policyL694k19h19 19 19 78826 78496 5 1126241 96014 139714 = true := by
  decide +kernel

private theorem partL694k19h19_59 : entry false policyL694k19h19 19 19 78496 78238 5 1123887 96014 139714 = true := by
  decide +kernel

private theorem partL694k19h19_61 : entry false policyL694k19h19 19 19 78238 76650 5 1122045 96014 117864 = true := by
  decide +kernel

private theorem partL694k19h19_62 : entry false policyL694k19h19 19 19 76650 75733 5 1110631 96014 117864 = true := by
  decide +kernel

private theorem partL694k19h19_63 : entry false policyL694k19h19 19 19 75733 75122 5 1103987 96014 117864 = true := by
  decide +kernel

private theorem partL694k19h19_64 : entry false policyL694k19h19 19 19 75122 74739 5 1099537 96014 117864 = true := by
  decide +kernel

private theorem partL694k19h19_65 : entry false policyL694k19h19 19 19 74739 74493 5 1096739 96014 117864 = true := by
  decide +kernel

private theorem partL694k19h19_66 : entry false policyL694k19h19 19 19 74493 74241 4 1094938 96014 117864 = true := by
  decide +kernel

private theorem partL694k19h19_67 : entry false policyL694k19h19 19 19 74241 73860 4 1093090 96014 117864 = true := by
  decide +kernel

private theorem partL694k19h19_68 : entry false policyL694k19h19 19 19 73860 73160 4 1090288 96014 117864 = true := by
  decide +kernel

private theorem partL694k19h19_69 : entry false policyL694k19h19 19 19 73160 72078 4 1085126 96014 117864 = true := by
  decide +kernel

private theorem partL694k19h19_70 : entry false policyL694k19h19 19 19 72078 70351 4 1077094 96014 117864 = true := by
  decide +kernel

private theorem partL694k19h19_71 : entry false policyL694k19h19 19 19 70351 67593 4 1064152 96014 117864 = true := by
  decide +kernel

private theorem partL694k19h19_72 : entry false policyL694k19h19 19 19 67593 63310 4 1043148 96014 117864 = true := by
  decide +kernel

private theorem partL694k19h19_73 : entry false policyL694k19h19 19 19 63310 56493 4 1009660 96014 117864 = true := by
  decide +kernel

private theorem partL694k19h19_74 : entry false policyL694k19h19 19 19 56493 45416 4 953932 96014 117864 = true := by
  decide +kernel

private theorem chainL694k19h19_75 : ChainAt false policyL694k19h19 19 19 45416 96014 117864 :=
  ChainAt.close (by decide +kernel : min 117864 (Maple.exteriorCost 45416) < 96014)

private theorem chainL694k19h19_63 : ChainAt false policyL694k19h19 19 19 75733 96014 117864 :=
  ChainAt.cons partL694k19h19_63 (ChainAt.cons partL694k19h19_64 (ChainAt.cons partL694k19h19_65 (ChainAt.cons partL694k19h19_66 (ChainAt.cons partL694k19h19_67 (ChainAt.cons partL694k19h19_68 (ChainAt.cons partL694k19h19_69 (ChainAt.cons partL694k19h19_70 (ChainAt.cons partL694k19h19_71 (ChainAt.cons partL694k19h19_72 (ChainAt.cons partL694k19h19_73 (ChainAt.cons partL694k19h19_74 (chainL694k19h19_75))))))))))))

private theorem partL694k19h19_76 : entry false policyL694k19h19 19 19 78238 76958 5 1122045 117864 139714 = true := by
  decide +kernel

private theorem partL694k19h19_77 : entry false policyL694k19h19 19 19 76958 76060 5 1112855 117864 139714 = true := by
  decide +kernel

private theorem partL694k19h19_78 : entry false policyL694k19h19 19 19 76060 75571 5 1106361 117864 139714 = true := by
  decide +kernel

private theorem partL694k19h19_79 : entry false policyL694k19h19 19 19 75571 75143 5 1102809 117864 139714 = true := by
  decide +kernel

private theorem partL694k19h19_80 : entry false policyL694k19h19 19 19 75143 74863 5 1099691 117864 139714 = true := by
  decide +kernel

private theorem partL694k19h19_82 : entry false policyL694k19h19 19 19 74863 73633 5 1097647 117864 128789 = true := by
  decide +kernel

private theorem partL694k19h19_83 : entry false policyL694k19h19 19 19 73633 72333 4 1088618 117864 128789 = true := by
  decide +kernel

private theorem partL694k19h19_84 : entry false policyL694k19h19 19 19 72333 70288 4 1078992 117864 128789 = true := by
  decide +kernel

private theorem partL694k19h19_85 : entry false policyL694k19h19 19 19 70288 66966 4 1063676 117864 128789 = true := by
  decide +kernel

private theorem partL694k19h19_86 : entry false policyL694k19h19 19 19 66966 61635 4 1038312 117864 128789 = true := by
  decide +kernel

private theorem partL694k19h19_87 : entry false policyL694k19h19 19 19 61635 52759 4 996256 117864 128789 = true := by
  decide +kernel

private theorem chainL694k19h19_88 : ChainAt false policyL694k19h19 19 19 52759 117864 128789 :=
  ChainAt.close (by decide +kernel : min 128789 (Maple.exteriorCost 52759) < 117864)

private theorem partL694k19h19_89 : entry false policyL694k19h19 19 19 74863 73548 5 1097647 128789 139714 = true := by
  decide +kernel

private theorem partL694k19h19_90 : entry false policyL694k19h19 19 19 73548 72266 4 1087990 128789 139714 = true := by
  decide +kernel

private theorem partL694k19h19_91 : entry false policyL694k19h19 19 19 72266 70156 4 1078494 128789 139714 = true := by
  decide +kernel

private theorem partL694k19h19_92 : entry false policyL694k19h19 19 19 70156 66620 4 1062680 128789 139714 = true := by
  decide +kernel

private theorem partL694k19h19_93 : entry false policyL694k19h19 19 19 66620 60752 4 1035636 128789 139714 = true := by
  decide +kernel

private theorem partL694k19h19_94 : entry false policyL694k19h19 19 19 60752 49418 5 989118 128789 139714 = true := by
  decide +kernel

private theorem chainL694k19h19_95 : ChainAt false policyL694k19h19 19 19 49418 128789 139714 :=
  ChainAt.close (by decide +kernel : min 139714 (Maple.exteriorCost 49418) < 128789)

private theorem chainL694k19h19_81 : ChainAt false policyL694k19h19 19 19 74863 117864 139714 :=
  ChainAt.split (mid:=128789) (ChainAt.cons partL694k19h19_82 (ChainAt.cons partL694k19h19_83 (ChainAt.cons partL694k19h19_84 (ChainAt.cons partL694k19h19_85 (ChainAt.cons partL694k19h19_86 (ChainAt.cons partL694k19h19_87 (chainL694k19h19_88))))))) (ChainAt.cons partL694k19h19_89 (ChainAt.cons partL694k19h19_90 (ChainAt.cons partL694k19h19_91 (ChainAt.cons partL694k19h19_92 (ChainAt.cons partL694k19h19_93 (ChainAt.cons partL694k19h19_94 (chainL694k19h19_95)))))))

private theorem chainL694k19h19_78 : ChainAt false policyL694k19h19 19 19 76060 117864 139714 :=
  ChainAt.cons partL694k19h19_78 (ChainAt.cons partL694k19h19_79 (ChainAt.cons partL694k19h19_80 (chainL694k19h19_81)))

private theorem chainL694k19h19_60 : ChainAt false policyL694k19h19 19 19 78238 96014 139714 :=
  ChainAt.split (mid:=117864) (ChainAt.cons partL694k19h19_61 (ChainAt.cons partL694k19h19_62 (chainL694k19h19_63))) (ChainAt.cons partL694k19h19_76 (ChainAt.cons partL694k19h19_77 (chainL694k19h19_78)))

private theorem partL694k19h19_96 : entry false policyL694k19h19 19 19 83297 81278 5 1157651 139714 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_97 : entry false policyL694k19h19 19 19 81278 79678 5 1143573 139714 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_98 : entry false policyL694k19h19 19 19 79678 78477 5 1132293 139714 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_99 : entry false policyL694k19h19 19 19 78477 77412 5 1123751 139714 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_100 : entry false policyL694k19h19 19 19 77412 76588 5 1116123 139714 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_101 : entry false policyL694k19h19 19 19 76588 75726 5 1110183 139714 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_102 : entry false policyL694k19h19 19 19 75726 74812 5 1103937 139714 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_103 : entry false policyL694k19h19 19 19 74812 74001 5 1097273 139714 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_104 : entry false policyL694k19h19 19 19 74001 73281 5 1091327 139714 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_105 : entry false policyL694k19h19 19 19 73281 72143 4 1086020 139714 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_106 : entry false policyL694k19h19 19 19 72143 70085 4 1077578 139714 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_107 : entry false policyL694k19h19 19 19 70085 66145 4 1062144 139714 1000000 = true := by
  decide +kernel

private theorem partL694k19h19_108 : entry false policyL694k19h19 19 19 66145 58078 5 1031948 139714 1000000 = true := by
  decide +kernel

private theorem chainL694k19h19_109 : ChainAt false policyL694k19h19 19 19 58078 139714 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 58078) < 139714)

private theorem chainL694k19h19_104 : ChainAt false policyL694k19h19 19 19 74001 139714 1000000 :=
  ChainAt.cons partL694k19h19_104 (ChainAt.cons partL694k19h19_105 (ChainAt.cons partL694k19h19_106 (ChainAt.cons partL694k19h19_107 (ChainAt.cons partL694k19h19_108 (chainL694k19h19_109)))))

private theorem chainL694k19h19_54 : ChainAt false policyL694k19h19 19 19 83297 96014 1000000 :=
  ChainAt.split (mid:=139714) (ChainAt.cons partL694k19h19_55 (ChainAt.cons partL694k19h19_56 (ChainAt.cons partL694k19h19_57 (ChainAt.cons partL694k19h19_58 (ChainAt.cons partL694k19h19_59 (chainL694k19h19_60)))))) (ChainAt.cons partL694k19h19_96 (ChainAt.cons partL694k19h19_97 (ChainAt.cons partL694k19h19_98 (ChainAt.cons partL694k19h19_99 (ChainAt.cons partL694k19h19_100 (ChainAt.cons partL694k19h19_101 (ChainAt.cons partL694k19h19_102 (ChainAt.cons partL694k19h19_103 (chainL694k19h19_104)))))))))

private theorem chainL694k19h19_49 : ChainAt false policyL694k19h19 19 19 86795 96014 1000000 :=
  ChainAt.cons partL694k19h19_49 (ChainAt.cons partL694k19h19_50 (ChainAt.cons partL694k19h19_51 (ChainAt.cons partL694k19h19_52 (ChainAt.cons partL694k19h19_53 (chainL694k19h19_54)))))

private theorem chainL694k19h19_12 : ChainAt false policyL694k19h19 19 19 86795 0 1000000 :=
  ChainAt.split (mid:=96014) (chainL694k19h19_13) (chainL694k19h19_49)

private theorem coverL694k19h19 : Covers false policyL694k19h19 19 19 :=
  ChainAt.cons partL694k19h19_0 (ChainAt.cons partL694k19h19_1 (ChainAt.cons partL694k19h19_2 (ChainAt.cons partL694k19h19_3 (ChainAt.cons partL694k19h19_4 (ChainAt.cons partL694k19h19_5 (ChainAt.cons partL694k19h19_6 (ChainAt.cons partL694k19h19_7 (ChainAt.cons partL694k19h19_8 (ChainAt.cons partL694k19h19_9 (ChainAt.cons partL694k19h19_10 (ChainAt.cons partL694k19h19_11 (chainL694k19h19_12))))))))))))

theorem rangeL694k19h19 : Section 694 696 19 19 :=
  section_of (p:=9507) (u:=102377) (P:=47044) coverL694k19h19 tollL694k19h19 gainL694k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
