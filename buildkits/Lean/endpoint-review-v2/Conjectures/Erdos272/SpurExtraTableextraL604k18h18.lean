module

public import Conjectures.Erdos272.SpurExtraLiteChain

/-! Refined column bounds for boards 604 to 631, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL604k18h18 : Mid.Policy := ⟨604, 631, 29, 18, 10257, 102272, false⟩

private theorem gainextraL604k18h18 : WorstPoint.Gram.checkGain true 17 42523 604 28 = true := by
  decide +kernel

private theorem tollextraL604k18h18 : WorstPoint.crestToll policyextraL604k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraL604k18h18_0 : entry false policyextraL604k18h18 18 18 254000 166287 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k18h18_1 : entry false policyextraL604k18h18 18 18 166287 148743 4 1635135 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k18h18_2 : entry false policyextraL604k18h18 18 18 148743 140025 4 1546691 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k18h18_3 : entry false policyextraL604k18h18 18 18 140025 135508 4 1500799 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k18h18_4 : entry false policyextraL604k18h18 18 18 135508 133380 4 1476459 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k18h18_5 : entry false policyextraL604k18h18 18 18 133380 132414 4 1464851 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k18h18_6 : entry false policyextraL604k18h18 18 18 132414 131798 4 1459551 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k18h18_7 : entry false policyextraL604k18h18 18 18 131798 131479 4 1456161 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k18h18_9 : entry false policyextraL604k18h18 18 18 131479 120701 4 1454403 0 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_10 : entry false policyextraL604k18h18 18 18 120701 111142 5 1393683 0 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_11 : entry false policyextraL604k18h18 18 18 111142 103274 5 1337521 0 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_12 : entry false policyextraL604k18h18 18 18 103274 98299 5 1289453 0 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_13 : entry false policyextraL604k18h18 18 18 98299 95018 5 1258109 0 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_14 : entry false policyextraL604k18h18 18 18 95018 93193 5 1237001 0 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_15 : entry false policyextraL604k18h18 18 18 93193 92100 5 1225103 0 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_16 : entry false policyextraL604k18h18 18 18 92100 91478 5 1217921 0 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_17 : entry false policyextraL604k18h18 18 18 91478 91064 5 1213815 0 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_18 : entry false policyextraL604k18h18 18 18 91064 90627 5 1211075 0 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_20 : entry false policyextraL604k18h18 18 18 90627 85913 5 1208175 0 77865 = true := by
  decide +kernel

private theorem partextraL604k18h18_21 : entry false policyextraL604k18h18 18 18 85913 83233 5 1176439 0 77865 = true := by
  decide +kernel

private theorem partextraL604k18h18_22 : entry false policyextraL604k18h18 18 18 83233 81589 5 1158007 0 77865 = true := by
  decide +kernel

private theorem partextraL604k18h18_23 : entry false policyextraL604k18h18 18 18 81589 80672 5 1146553 0 77865 = true := by
  decide +kernel

private theorem partextraL604k18h18_24 : entry false policyextraL604k18h18 18 18 80672 80128 5 1140115 0 77865 = true := by
  decide +kernel

private theorem partextraL604k18h18_25 : entry false policyextraL604k18h18 18 18 80128 79821 5 1136277 0 77865 = true := by
  decide +kernel

private theorem partextraL604k18h18_27 : entry false policyextraL604k18h18 18 18 79821 76471 4 740179874284 0 38932 = true := by
  decide +kernel

private theorem partextraL604k18h18_28 : entry false policyextraL604k18h18 18 18 76471 71875 4 754141864276 0 38932 = true := by
  decide +kernel

private theorem partextraL604k18h18_29 : entry false policyextraL604k18h18 18 18 71875 65562 4 773463849844 0 38932 = true := by
  decide +kernel

private theorem partextraL604k18h18_30 : entry false policyextraL604k18h18 18 18 65562 56932 4 800331828534 0 38932 = true := by
  decide +kernel

private theorem partextraL604k18h18_31 : entry false policyextraL604k18h18 18 18 56932 45056 4 837697796114 0 38932 = true := by
  decide +kernel

private theorem partextraL604k18h18_32 : entry false policyextraL604k18h18 18 18 45056 28748 4 890403743458 0 38932 = true := by
  decide +kernel

private theorem partextraL604k18h18_33 : entry false policyextraL604k18h18 18 18 28748 1261 4 682210 0 38932 = true := by
  decide +kernel

private theorem partextraL604k18h18_34 : entry false policyextraL604k18h18 18 18 1261 0 2 146044 0 38932 = true := by
  decide +kernel

private theorem chainextraL604k18h18_27 : ChainAt false policyextraL604k18h18 18 18 79821 0 38932 :=
  ChainAt.cons partextraL604k18h18_27 (ChainAt.cons partextraL604k18h18_28 (ChainAt.cons partextraL604k18h18_29 (ChainAt.cons partextraL604k18h18_30 (ChainAt.cons partextraL604k18h18_31 (ChainAt.cons partextraL604k18h18_32 (ChainAt.cons partextraL604k18h18_33 (ChainAt.endAt partextraL604k18h18_34)))))))

private theorem partextraL604k18h18_35 : entry false policyextraL604k18h18 18 18 79821 77881 5 1067637 38932 77865 = true := by
  decide +kernel

private theorem partextraL604k18h18_36 : entry false policyextraL604k18h18 18 18 77881 76630 5 1051765 38932 77865 = true := by
  decide +kernel

private theorem partextraL604k18h18_37 : entry false policyextraL604k18h18 18 18 76630 75944 5 1041391 38932 77865 = true := by
  decide +kernel

private theorem partextraL604k18h18_38 : entry false policyextraL604k18h18 18 18 75944 75531 5 1035653 38932 77865 = true := by
  decide +kernel

private theorem partextraL604k18h18_39 : entry false policyextraL604k18h18 18 18 75531 75283 5 1032183 38932 77865 = true := by
  decide +kernel

private theorem partextraL604k18h18_41 : entry false policyextraL604k18h18 18 18 75283 70100 4 611333641424 38932 58398 = true := by
  decide +kernel

private theorem partextraL604k18h18_42 : entry false policyextraL604k18h18 18 18 70100 62941 4 632697618002 38932 58398 = true := by
  decide +kernel

private theorem partextraL604k18h18_43 : entry false policyextraL604k18h18 18 18 62941 53074 4 662601582118 38932 58398 = true := by
  decide +kernel

private theorem partextraL604k18h18_44 : entry false policyextraL604k18h18 18 18 53074 39342 4 704605523890 38932 58398 = true := by
  decide +kernel

private theorem partextraL604k18h18_45 : entry false policyextraL604k18h18 18 18 39342 19774 4 764695415838 38932 58398 = true := by
  decide +kernel

private theorem partextraL604k18h18_46 : entry false policyextraL604k18h18 18 18 19774 0 3 902681089382 38932 58398 = true := by
  decide +kernel

private theorem partextraL604k18h18_47 : entry false policyextraL604k18h18 18 18 75283 72560 4 538451525842 58398 77865 = true := by
  decide +kernel

private theorem partextraL604k18h18_48 : entry false policyextraL604k18h18 18 18 72560 68843 4 549527511404 58398 77865 = true := by
  decide +kernel

private theorem partextraL604k18h18_49 : entry false policyextraL604k18h18 18 18 68843 63757 4 564745490492 58398 77865 = true := by
  decide +kernel

private theorem partextraL604k18h18_50 : entry false policyextraL604k18h18 18 18 63757 56792 4 585765459268 58398 77865 = true := by
  decide +kernel

private theorem partextraL604k18h18_51 : entry false policyextraL604k18h18 18 18 56792 47189 4 614929410358 58398 77865 = true := by
  decide +kernel

private theorem partextraL604k18h18_52 : entry false policyextraL604k18h18 18 18 47189 33613 4 655891325760 58398 77865 = true := by
  decide +kernel

private theorem partextraL604k18h18_53 : entry false policyextraL604k18h18 18 18 33613 9303 4 411082 58398 77865 = true := by
  decide +kernel

private theorem chainextraL604k18h18_54 : ChainAt false policyextraL604k18h18 18 18 9303 58398 77865 :=
  ChainAt.close (by decide +kernel : min 77865 (Maple.exteriorCost 9303) < 58398)

private theorem chainextraL604k18h18_40 : ChainAt false policyextraL604k18h18 18 18 75283 38932 77865 :=
  ChainAt.split (mid:=58398) (ChainAt.cons partextraL604k18h18_41 (ChainAt.cons partextraL604k18h18_42 (ChainAt.cons partextraL604k18h18_43 (ChainAt.cons partextraL604k18h18_44 (ChainAt.cons partextraL604k18h18_45 (ChainAt.endAt partextraL604k18h18_46)))))) (ChainAt.cons partextraL604k18h18_47 (ChainAt.cons partextraL604k18h18_48 (ChainAt.cons partextraL604k18h18_49 (ChainAt.cons partextraL604k18h18_50 (ChainAt.cons partextraL604k18h18_51 (ChainAt.cons partextraL604k18h18_52 (ChainAt.cons partextraL604k18h18_53 (chainextraL604k18h18_54))))))))

private theorem chainextraL604k18h18_35 : ChainAt false policyextraL604k18h18 18 18 79821 38932 77865 :=
  ChainAt.cons partextraL604k18h18_35 (ChainAt.cons partextraL604k18h18_36 (ChainAt.cons partextraL604k18h18_37 (ChainAt.cons partextraL604k18h18_38 (ChainAt.cons partextraL604k18h18_39 (chainextraL604k18h18_40)))))

private theorem chainextraL604k18h18_26 : ChainAt false policyextraL604k18h18 18 18 79821 0 77865 :=
  ChainAt.split (mid:=38932) (chainextraL604k18h18_27) (chainextraL604k18h18_35)

private theorem partextraL604k18h18_55 : entry false policyextraL604k18h18 18 18 90627 87179 5 1082425 77865 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_56 : entry false policyextraL604k18h18 18 18 87179 84968 5 1052031 77865 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_57 : entry false policyextraL604k18h18 18 18 84968 83487 5 1031981 77865 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_58 : entry false policyextraL604k18h18 18 18 83487 82563 5 1018291 77865 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_59 : entry false policyextraL604k18h18 18 18 82563 81982 5 1009637 77865 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_60 : entry false policyextraL604k18h18 18 18 81982 81608 5 1004151 77865 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_61 : entry false policyextraL604k18h18 18 18 81608 81371 5 1000601 77865 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_63 : entry false policyextraL604k18h18 18 18 81371 78970 5 998343 77865 116798 = true := by
  decide +kernel

private theorem partextraL604k18h18_64 : entry false policyextraL604k18h18 18 18 78970 77402 5 975117 77865 116798 = true := by
  decide +kernel

private theorem partextraL604k18h18_65 : entry false policyextraL604k18h18 18 18 77402 76318 5 959585 77865 116798 = true := by
  decide +kernel

private theorem partextraL604k18h18_66 : entry false policyextraL604k18h18 18 18 76318 75684 5 948667 77865 116798 = true := by
  decide +kernel

private theorem partextraL604k18h18_67 : entry false policyextraL604k18h18 18 18 75684 75236 5 942213 77865 116798 = true := by
  decide +kernel

private theorem partextraL604k18h18_68 : entry false policyextraL604k18h18 18 18 75236 74955 5 937619 77865 116798 = true := by
  decide +kernel

private theorem partextraL604k18h18_69 : entry false policyextraL604k18h18 18 18 74955 74704 5 934723 77865 116798 = true := by
  decide +kernel

private theorem partextraL604k18h18_71 : entry false policyextraL604k18h18 18 18 74704 73213 5 932129 77865 97331 = true := by
  decide +kernel

private theorem partextraL604k18h18_72 : entry false policyextraL604k18h18 18 18 73213 71707 5 433607350132 77865 97331 = true := by
  decide +kernel

private theorem partextraL604k18h18_73 : entry false policyextraL604k18h18 18 18 71707 69666 5 439563339998 77865 97331 = true := by
  decide +kernel

private theorem partextraL604k18h18_74 : entry false policyextraL604k18h18 18 18 69666 66896 5 447665325718 77865 97331 = true := by
  decide +kernel

private theorem partextraL604k18h18_75 : entry false policyextraL604k18h18 18 18 66896 63113 5 458713305224 77865 97331 = true := by
  decide +kernel

private theorem partextraL604k18h18_76 : entry false policyextraL604k18h18 18 18 63113 57932 5 473901274832 77865 97331 = true := by
  decide +kernel

private theorem partextraL604k18h18_77 : entry false policyextraL604k18h18 18 18 57932 50673 5 494891227546 77865 97331 = true := by
  decide +kernel

private theorem partextraL604k18h18_78 : entry false policyextraL604k18h18 18 18 50673 40157 5 524683144956 77865 97331 = true := by
  decide +kernel

private theorem partextraL604k18h18_79 : entry false policyextraL604k18h18 18 18 40157 18650 5 568674937794 77865 97331 = true := by
  decide +kernel

private theorem chainextraL604k18h18_80 : ChainAt false policyextraL604k18h18 18 18 18650 77865 97331 :=
  ChainAt.close (by decide +kernel : min 97331 (Maple.exteriorCost 18650) < 77865)

private theorem chainextraL604k18h18_76 : ChainAt false policyextraL604k18h18 18 18 63113 77865 97331 :=
  ChainAt.cons partextraL604k18h18_76 (ChainAt.cons partextraL604k18h18_77 (ChainAt.cons partextraL604k18h18_78 (ChainAt.cons partextraL604k18h18_79 (chainextraL604k18h18_80))))

private theorem partextraL604k18h18_81 : entry false policyextraL604k18h18 18 18 74704 72673 5 872837 97331 116798 = true := by
  decide +kernel

private theorem partextraL604k18h18_82 : entry false policyextraL604k18h18 18 18 72673 71238 5 848289 97331 116798 = true := by
  decide +kernel

private theorem partextraL604k18h18_83 : entry false policyextraL604k18h18 18 18 71238 70192 5 830371 97331 116798 = true := by
  decide +kernel

private theorem partextraL604k18h18_84 : entry false policyextraL604k18h18 18 18 70192 69060 5 374157191138 97331 116798 = true := by
  decide +kernel

private theorem partextraL604k18h18_85 : entry false policyextraL604k18h18 18 18 69060 67502 5 378617180774 97331 116798 = true := by
  decide +kernel

private theorem partextraL604k18h18_86 : entry false policyextraL604k18h18 18 18 67502 65375 5 384769165906 97331 116798 = true := by
  decide +kernel

private theorem partextraL604k18h18_87 : entry false policyextraL604k18h18 18 18 65375 62347 5 393201144354 97331 116798 = true := by
  decide +kernel

private theorem partextraL604k18h18_88 : entry false policyextraL604k18h18 18 18 62347 58005 5 405265110678 97331 116798 = true := by
  decide +kernel

private theorem partextraL604k18h18_89 : entry false policyextraL604k18h18 18 18 58005 51627 5 422693054166 97331 116798 = true := by
  decide +kernel

private theorem partextraL604k18h18_90 : entry false policyextraL604k18h18 18 18 51627 39154 5 448574939260 97331 116798 = true := by
  decide +kernel

private theorem chainextraL604k18h18_91 : ChainAt false policyextraL604k18h18 18 18 39154 97331 116798 :=
  ChainAt.close (by decide +kernel : min 116798 (Maple.exteriorCost 39154) < 97331)

private theorem chainextraL604k18h18_86 : ChainAt false policyextraL604k18h18 18 18 67502 97331 116798 :=
  ChainAt.cons partextraL604k18h18_86 (ChainAt.cons partextraL604k18h18_87 (ChainAt.cons partextraL604k18h18_88 (ChainAt.cons partextraL604k18h18_89 (ChainAt.cons partextraL604k18h18_90 (chainextraL604k18h18_91)))))

private theorem chainextraL604k18h18_70 : ChainAt false policyextraL604k18h18 18 18 74704 77865 116798 :=
  ChainAt.split (mid:=97331) (ChainAt.cons partextraL604k18h18_71 (ChainAt.cons partextraL604k18h18_72 (ChainAt.cons partextraL604k18h18_73 (ChainAt.cons partextraL604k18h18_74 (ChainAt.cons partextraL604k18h18_75 (chainextraL604k18h18_76)))))) (ChainAt.cons partextraL604k18h18_81 (ChainAt.cons partextraL604k18h18_82 (ChainAt.cons partextraL604k18h18_83 (ChainAt.cons partextraL604k18h18_84 (ChainAt.cons partextraL604k18h18_85 (chainextraL604k18h18_86))))))

private theorem partextraL604k18h18_92 : entry false policyextraL604k18h18 18 18 81371 78051 5 887305 116798 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_93 : entry false policyextraL604k18h18 18 18 78051 75469 5 845051 116798 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_94 : entry false policyextraL604k18h18 18 18 75469 73523 5 810037 116798 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_95 : entry false policyextraL604k18h18 18 18 73523 71958 5 782163 116798 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_96 : entry false policyextraL604k18h18 18 18 71958 70656 5 758665 116798 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_97 : entry false policyextraL604k18h18 18 18 70656 69342 5 738277 116798 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_98 : entry false policyextraL604k18h18 18 18 69342 68092 5 716821 116798 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_99 : entry false policyextraL604k18h18 18 18 68092 66892 5 695479 116798 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_100 : entry false policyextraL604k18h18 18 18 66892 65574 5 674009 116798 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_101 : entry false policyextraL604k18h18 18 18 65574 64088 5 649140 116798 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_102 : entry false policyextraL604k18h18 18 18 64088 61037 5 327268946430 116798 155731 = true := by
  decide +kernel

private theorem partextraL604k18h18_103 : entry false policyextraL604k18h18 18 18 61037 54238 5 339340888024 116798 155731 = true := by
  decide +kernel

private theorem chainextraL604k18h18_104 : ChainAt false policyextraL604k18h18 18 18 54238 116798 155731 :=
  ChainAt.close (by decide +kernel : min 155731 (Maple.exteriorCost 54238) < 116798)

private theorem chainextraL604k18h18_62 : ChainAt false policyextraL604k18h18 18 18 81371 77865 155731 :=
  ChainAt.split (mid:=116798) (ChainAt.cons partextraL604k18h18_63 (ChainAt.cons partextraL604k18h18_64 (ChainAt.cons partextraL604k18h18_65 (ChainAt.cons partextraL604k18h18_66 (ChainAt.cons partextraL604k18h18_67 (ChainAt.cons partextraL604k18h18_68 (ChainAt.cons partextraL604k18h18_69 (chainextraL604k18h18_70)))))))) (ChainAt.cons partextraL604k18h18_92 (ChainAt.cons partextraL604k18h18_93 (ChainAt.cons partextraL604k18h18_94 (ChainAt.cons partextraL604k18h18_95 (ChainAt.cons partextraL604k18h18_96 (ChainAt.cons partextraL604k18h18_97 (ChainAt.cons partextraL604k18h18_98 (ChainAt.cons partextraL604k18h18_99 (ChainAt.cons partextraL604k18h18_100 (ChainAt.cons partextraL604k18h18_101 (ChainAt.cons partextraL604k18h18_102 (ChainAt.cons partextraL604k18h18_103 (chainextraL604k18h18_104)))))))))))))

private theorem chainextraL604k18h18_19 : ChainAt false policyextraL604k18h18 18 18 90627 0 155731 :=
  ChainAt.split (mid:=77865) (ChainAt.cons partextraL604k18h18_20 (ChainAt.cons partextraL604k18h18_21 (ChainAt.cons partextraL604k18h18_22 (ChainAt.cons partextraL604k18h18_23 (ChainAt.cons partextraL604k18h18_24 (ChainAt.cons partextraL604k18h18_25 (chainextraL604k18h18_26))))))) (ChainAt.cons partextraL604k18h18_55 (ChainAt.cons partextraL604k18h18_56 (ChainAt.cons partextraL604k18h18_57 (ChainAt.cons partextraL604k18h18_58 (ChainAt.cons partextraL604k18h18_59 (ChainAt.cons partextraL604k18h18_60 (ChainAt.cons partextraL604k18h18_61 (chainextraL604k18h18_62))))))))

private theorem chainextraL604k18h18_13 : ChainAt false policyextraL604k18h18 18 18 98299 0 155731 :=
  ChainAt.cons partextraL604k18h18_13 (ChainAt.cons partextraL604k18h18_14 (ChainAt.cons partextraL604k18h18_15 (ChainAt.cons partextraL604k18h18_16 (ChainAt.cons partextraL604k18h18_17 (ChainAt.cons partextraL604k18h18_18 (chainextraL604k18h18_19))))))

private theorem partextraL604k18h18_105 : entry false policyextraL604k18h18 18 18 131479 118816 5 1292615 155731 1000000 = true := by
  decide +kernel

private theorem partextraL604k18h18_106 : entry false policyextraL604k18h18 18 18 118816 108211 5 1182769 155731 1000000 = true := by
  decide +kernel

private theorem partextraL604k18h18_107 : entry false policyextraL604k18h18 18 18 108211 99039 5 1078705 155731 1000000 = true := by
  decide +kernel

private theorem partextraL604k18h18_108 : entry false policyextraL604k18h18 18 18 99039 90849 5 975603 155731 1000000 = true := by
  decide +kernel

private theorem partextraL604k18h18_109 : entry false policyextraL604k18h18 18 18 90849 83244 5 867501 155731 1000000 = true := by
  decide +kernel

private theorem partextraL604k18h18_110 : entry false policyextraL604k18h18 18 18 83244 75219 5 743325 155731 1000000 = true := by
  decide +kernel

private theorem partextraL604k18h18_111 : entry false policyextraL604k18h18 18 18 75219 64873 5 549269 155731 1000000 = true := by
  decide +kernel

private theorem chainextraL604k18h18_112 : ChainAt false policyextraL604k18h18 18 18 64873 155731 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 64873) < 155731)

private theorem chainextraL604k18h18_109 : ChainAt false policyextraL604k18h18 18 18 90849 155731 1000000 :=
  ChainAt.cons partextraL604k18h18_109 (ChainAt.cons partextraL604k18h18_110 (ChainAt.cons partextraL604k18h18_111 (chainextraL604k18h18_112)))

private theorem chainextraL604k18h18_8 : ChainAt false policyextraL604k18h18 18 18 131479 0 1000000 :=
  ChainAt.split (mid:=155731) (ChainAt.cons partextraL604k18h18_9 (ChainAt.cons partextraL604k18h18_10 (ChainAt.cons partextraL604k18h18_11 (ChainAt.cons partextraL604k18h18_12 (chainextraL604k18h18_13))))) (ChainAt.cons partextraL604k18h18_105 (ChainAt.cons partextraL604k18h18_106 (ChainAt.cons partextraL604k18h18_107 (ChainAt.cons partextraL604k18h18_108 (chainextraL604k18h18_109)))))

private theorem coverextraL604k18h18 : Covers false policyextraL604k18h18 18 18 :=
  ChainAt.cons partextraL604k18h18_0 (ChainAt.cons partextraL604k18h18_1 (ChainAt.cons partextraL604k18h18_2 (ChainAt.cons partextraL604k18h18_3 (ChainAt.cons partextraL604k18h18_4 (ChainAt.cons partextraL604k18h18_5 (ChainAt.cons partextraL604k18h18_6 (ChainAt.cons partextraL604k18h18_7 (chainextraL604k18h18_8))))))))

theorem rangeextraL604k18h18 : Section 604 631 18 18 :=
  section_of (k:=18) (H:=18) (N:=604) (M:=631) (p:=10257) (u:=102272) (P:=42523) coverextraL604k18h18 tollextraL604k18h18 gainextraL604k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
