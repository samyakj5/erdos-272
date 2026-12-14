module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 697 to 702, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL697k18h18 : Mid.Policy := ⟨697, 702, 8, 5, 9035, 100982, false⟩

private theorem gainL697k18h18 : WorstPoint.Gram.checkGain true 17 43520 697 6 = true := by
  decide +kernel

private theorem tollL697k18h18 : WorstPoint.hitToll policyL697k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL697k18h18_0 : entry false policyL697k18h18 18 18 254000 139800 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_1 : entry false policyL697k18h18 18 18 139800 118548 4 1498795 0 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_2 : entry false policyL697k18h18 18 18 118548 102454 4 1380435 0 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_3 : entry false policyL697k18h18 18 18 102454 92037 4 1283539 0 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_4 : entry false policyL697k18h18 18 18 92037 85689 4 1216707 0 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_5 : entry false policyL697k18h18 18 18 85689 82194 4 1174109 0 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_6 : entry false policyL697k18h18 18 18 82194 79939 4 1149981 0 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_7 : entry false policyL697k18h18 18 18 79939 78538 4 1134141 0 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_8 : entry false policyL697k18h18 18 18 78538 77578 5 1124187 0 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_9 : entry false policyL697k18h18 18 18 77578 76994 5 1117315 0 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_10 : entry false policyL697k18h18 18 18 76994 76586 5 1113113 0 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_11 : entry false policyL697k18h18 18 18 76586 76327 5 1110169 0 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_13 : entry false policyL697k18h18 18 18 76327 71501 5 1108295 0 83259 = true := by
  decide +kernel

private theorem partL697k18h18_14 : entry false policyL697k18h18 18 18 71501 68385 5 1072789 0 83259 = true := by
  decide +kernel

private theorem partL697k18h18_15 : entry false policyL697k18h18 18 18 68385 66573 5 1049223 0 83259 = true := by
  decide +kernel

private theorem partL697k18h18_16 : entry false policyL697k18h18 18 18 66573 65607 5 1035271 0 83259 = true := by
  decide +kernel

private theorem partL697k18h18_17 : entry false policyL697k18h18 18 18 65607 65074 5 1027757 0 83259 = true := by
  decide +kernel

private theorem partL697k18h18_18 : entry false policyL697k18h18 18 18 65074 64458 5 1023587 0 83259 = true := by
  decide +kernel

private theorem partL697k18h18_19 : entry false policyL697k18h18 18 18 64458 64040 5 1018745 0 83259 = true := by
  decide +kernel

private theorem partL697k18h18_20 : entry false policyL697k18h18 18 18 64040 63779 5 1015447 0 83259 = true := by
  decide +kernel

private theorem partL697k18h18_22 : entry false policyL697k18h18 18 18 63779 61247 5 1013383 0 41629 = true := by
  decide +kernel

private theorem partL697k18h18_23 : entry false policyL697k18h18 18 18 61247 59755 5 993127 0 41629 = true := by
  decide +kernel

private theorem partL697k18h18_24 : entry false policyL697k18h18 18 18 59755 58837 5 980995 0 41629 = true := by
  decide +kernel

private theorem partL697k18h18_25 : entry false policyL697k18h18 18 18 58837 58252 5 973455 0 41629 = true := by
  decide +kernel

private theorem partL697k18h18_26 : entry false policyL697k18h18 18 18 58252 57232 4 968620 0 41629 = true := by
  decide +kernel

private theorem partL697k18h18_27 : entry false policyL697k18h18 18 18 57232 55379 4 960130 0 41629 = true := by
  decide +kernel

private theorem partL697k18h18_28 : entry false policyL697k18h18 18 18 55379 52092 4 944510 0 41629 = true := by
  decide +kernel

private theorem partL697k18h18_29 : entry false policyL697k18h18 18 18 52092 46084 4 916148 0 41629 = true := by
  decide +kernel

private theorem partL697k18h18_30 : entry false policyL697k18h18 18 18 46084 35030 4 861888 0 41629 = true := by
  decide +kernel

private theorem partL697k18h18_31 : entry false policyL697k18h18 18 18 35030 13836 4 751854 0 41629 = true := by
  decide +kernel

private theorem partL697k18h18_32 : entry false policyL697k18h18 18 18 13836 0 2 473708 0 41629 = true := by
  decide +kernel

private theorem chainL697k18h18_27 : ChainAt false policyL697k18h18 18 18 57232 0 41629 :=
  ChainAt.cons partL697k18h18_27 (ChainAt.cons partL697k18h18_28 (ChainAt.cons partL697k18h18_29 (ChainAt.cons partL697k18h18_30 (ChainAt.cons partL697k18h18_31 (ChainAt.endAt partL697k18h18_32)))))

private theorem partL697k18h18_33 : entry false policyL697k18h18 18 18 63779 62947 5 1013383 41629 83259 = true := by
  decide +kernel

private theorem partL697k18h18_34 : entry false policyL697k18h18 18 18 62947 62425 5 1006771 41629 83259 = true := by
  decide +kernel

private theorem partL697k18h18_35 : entry false policyL697k18h18 18 18 62425 62118 5 1002601 41629 83259 = true := by
  decide +kernel

private theorem partL697k18h18_37 : entry false policyL697k18h18 18 18 62118 60540 5 1000141 41629 62444 = true := by
  decide +kernel

private theorem partL697k18h18_38 : entry false policyL697k18h18 18 18 60540 59464 5 987397 41629 62444 = true := by
  decide +kernel

private theorem partL697k18h18_39 : entry false policyL697k18h18 18 18 59464 58466 4 978610 41629 62444 = true := by
  decide +kernel

private theorem partL697k18h18_40 : entry false policyL697k18h18 18 18 58466 56675 4 970390 41629 62444 = true := by
  decide +kernel

private theorem partL697k18h18_41 : entry false policyL697k18h18 18 18 56675 53470 4 955462 41629 62444 = true := by
  decide +kernel

private theorem partL697k18h18_42 : entry false policyL697k18h18 18 18 53470 47715 4 928144 41629 62444 = true := by
  decide +kernel

private theorem partL697k18h18_43 : entry false policyL697k18h18 18 18 47715 37227 4 876952 41629 62444 = true := by
  decide +kernel

private theorem partL697k18h18_44 : entry false policyL697k18h18 18 18 37227 17513 4 774972 41629 62444 = true := by
  decide +kernel

private theorem chainL697k18h18_45 : ChainAt false policyL697k18h18 18 18 17513 41629 62444 :=
  ChainAt.close (by decide +kernel : min 62444 (Maple.exteriorCost 17513) < 41629)

private theorem chainL697k18h18_38 : ChainAt false policyL697k18h18 18 18 60540 41629 62444 :=
  ChainAt.cons partL697k18h18_38 (ChainAt.cons partL697k18h18_39 (ChainAt.cons partL697k18h18_40 (ChainAt.cons partL697k18h18_41 (ChainAt.cons partL697k18h18_42 (ChainAt.cons partL697k18h18_43 (ChainAt.cons partL697k18h18_44 (chainL697k18h18_45)))))))

private theorem partL697k18h18_46 : entry false policyL697k18h18 18 18 62118 61012 5 1000141 62444 83259 = true := by
  decide +kernel

private theorem partL697k18h18_47 : entry false policyL697k18h18 18 18 61012 60257 5 991227 62444 83259 = true := by
  decide +kernel

private theorem partL697k18h18_48 : entry false policyL697k18h18 18 18 60257 59689 5 985095 62444 83259 = true := by
  decide +kernel

private theorem partL697k18h18_49 : entry false policyL697k18h18 18 18 59689 58703 4 980454 62444 83259 = true := by
  decide +kernel

private theorem partL697k18h18_50 : entry false policyL697k18h18 18 18 58703 56930 4 972350 62444 83259 = true := by
  decide +kernel

private theorem partL697k18h18_51 : entry false policyL697k18h18 18 18 56930 53744 4 957602 62444 83259 = true := by
  decide +kernel

private theorem partL697k18h18_52 : entry false policyL697k18h18 18 18 53744 48017 4 930512 62444 83259 = true := by
  decide +kernel

private theorem partL697k18h18_53 : entry false policyL697k18h18 18 18 48017 37482 4 879712 62444 83259 = true := by
  decide +kernel

private theorem partL697k18h18_54 : entry false policyL697k18h18 18 18 37482 16861 4 777612 62444 83259 = true := by
  decide +kernel

private theorem chainL697k18h18_55 : ChainAt false policyL697k18h18 18 18 16861 62444 83259 :=
  ChainAt.close (by decide +kernel : min 83259 (Maple.exteriorCost 16861) < 62444)

private theorem chainL697k18h18_47 : ChainAt false policyL697k18h18 18 18 61012 62444 83259 :=
  ChainAt.cons partL697k18h18_47 (ChainAt.cons partL697k18h18_48 (ChainAt.cons partL697k18h18_49 (ChainAt.cons partL697k18h18_50 (ChainAt.cons partL697k18h18_51 (ChainAt.cons partL697k18h18_52 (ChainAt.cons partL697k18h18_53 (ChainAt.cons partL697k18h18_54 (chainL697k18h18_55))))))))

private theorem chainL697k18h18_36 : ChainAt false policyL697k18h18 18 18 62118 41629 83259 :=
  ChainAt.split (mid:=62444) (ChainAt.cons partL697k18h18_37 (chainL697k18h18_38)) (ChainAt.cons partL697k18h18_46 (chainL697k18h18_47))

private theorem chainL697k18h18_21 : ChainAt false policyL697k18h18 18 18 63779 0 83259 :=
  ChainAt.split (mid:=41629) (ChainAt.cons partL697k18h18_22 (ChainAt.cons partL697k18h18_23 (ChainAt.cons partL697k18h18_24 (ChainAt.cons partL697k18h18_25 (ChainAt.cons partL697k18h18_26 (chainL697k18h18_27)))))) (ChainAt.cons partL697k18h18_33 (ChainAt.cons partL697k18h18_34 (ChainAt.cons partL697k18h18_35 (chainL697k18h18_36))))

private theorem chainL697k18h18_13 : ChainAt false policyL697k18h18 18 18 76327 0 83259 :=
  ChainAt.cons partL697k18h18_13 (ChainAt.cons partL697k18h18_14 (ChainAt.cons partL697k18h18_15 (ChainAt.cons partL697k18h18_16 (ChainAt.cons partL697k18h18_17 (ChainAt.cons partL697k18h18_18 (ChainAt.cons partL697k18h18_19 (ChainAt.cons partL697k18h18_20 (chainL697k18h18_21))))))))

private theorem partL697k18h18_56 : entry false policyL697k18h18 18 18 76327 74665 5 1108295 83259 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_57 : entry false policyL697k18h18 18 18 74665 73485 5 1096197 83259 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_58 : entry false policyL697k18h18 18 18 73485 72627 5 1087527 83259 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_59 : entry false policyL697k18h18 18 18 72627 71772 5 1081177 83259 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_60 : entry false policyL697k18h18 18 18 71772 70894 5 1074813 83259 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_61 : entry false policyL697k18h18 18 18 70894 70228 5 1068239 83259 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_62 : entry false policyL697k18h18 18 18 70228 69759 5 1063225 83259 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_63 : entry false policyL697k18h18 18 18 69759 69412 5 1059679 83259 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_64 : entry false policyL697k18h18 18 18 69412 69148 5 1057049 83259 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_65 : entry false policyL697k18h18 18 18 69148 68831 5 1055043 83259 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_66 : entry false policyL697k18h18 18 18 68831 68600 5 1052629 83259 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_68 : entry false policyL697k18h18 18 18 68600 66590 5 1050867 83259 115719 = true := by
  decide +kernel

private theorem partL697k18h18_69 : entry false policyL697k18h18 18 18 66590 65340 5 1035403 83259 115719 = true := by
  decide +kernel

private theorem partL697k18h18_70 : entry false policyL697k18h18 18 18 65340 64196 5 1025669 83259 115719 = true := by
  decide +kernel

private theorem partL697k18h18_71 : entry false policyL697k18h18 18 18 64196 63418 5 1016679 83259 115719 = true := by
  decide +kernel

private theorem partL697k18h18_72 : entry false policyL697k18h18 18 18 63418 62836 5 1010519 83259 115719 = true := by
  decide +kernel

private theorem partL697k18h18_73 : entry false policyL697k18h18 18 18 62836 62444 5 1005887 83259 115719 = true := by
  decide +kernel

private theorem partL697k18h18_74 : entry false policyL697k18h18 18 18 62444 62189 5 1002753 83259 115719 = true := by
  decide +kernel

private theorem partL697k18h18_76 : entry false policyL697k18h18 18 18 62189 60762 5 1000711 83259 99489 = true := by
  decide +kernel

private theorem partL697k18h18_77 : entry false policyL697k18h18 18 18 60762 59705 5 989199 83259 99489 = true := by
  decide +kernel

private theorem partL697k18h18_78 : entry false policyL697k18h18 18 18 59705 58010 4 980586 83259 99489 = true := by
  decide +kernel

private theorem partL697k18h18_79 : entry false policyL697k18h18 18 18 58010 54931 4 966612 83259 99489 = true := by
  decide +kernel

private theorem partL697k18h18_80 : entry false policyL697k18h18 18 18 54931 49367 4 940696 83259 99489 = true := by
  decide +kernel

private theorem partL697k18h18_81 : entry false policyL697k18h18 18 18 49367 38935 4 891948 83259 99489 = true := by
  decide +kernel

private theorem chainL697k18h18_82 : ChainAt false policyL697k18h18 18 18 38935 83259 99489 :=
  ChainAt.close (by decide +kernel : min 99489 (Maple.exteriorCost 38935) < 83259)

private theorem partL697k18h18_83 : entry false policyL697k18h18 18 18 62189 60410 5 1000711 99489 115719 = true := by
  decide +kernel

private theorem partL697k18h18_84 : entry false policyL697k18h18 18 18 60410 58624 4 986338 99489 115719 = true := by
  decide +kernel

private theorem partL697k18h18_85 : entry false policyL697k18h18 18 18 58624 55259 4 971696 99489 115719 = true := by
  decide +kernel

private theorem partL697k18h18_86 : entry false policyL697k18h18 18 18 55259 49043 4 943490 99489 115719 = true := by
  decide +kernel

private theorem partL697k18h18_87 : entry false policyL697k18h18 18 18 49043 35619 4 889028 99489 115719 = true := by
  decide +kernel

private theorem chainL697k18h18_88 : ChainAt false policyL697k18h18 18 18 35619 99489 115719 :=
  ChainAt.close (by decide +kernel : min 115719 (Maple.exteriorCost 35619) < 99489)

private theorem chainL697k18h18_75 : ChainAt false policyL697k18h18 18 18 62189 83259 115719 :=
  ChainAt.split (mid:=99489) (ChainAt.cons partL697k18h18_76 (ChainAt.cons partL697k18h18_77 (ChainAt.cons partL697k18h18_78 (ChainAt.cons partL697k18h18_79 (ChainAt.cons partL697k18h18_80 (ChainAt.cons partL697k18h18_81 (chainL697k18h18_82))))))) (ChainAt.cons partL697k18h18_83 (ChainAt.cons partL697k18h18_84 (ChainAt.cons partL697k18h18_85 (ChainAt.cons partL697k18h18_86 (ChainAt.cons partL697k18h18_87 (chainL697k18h18_88))))))

private theorem chainL697k18h18_70 : ChainAt false policyL697k18h18 18 18 65340 83259 115719 :=
  ChainAt.cons partL697k18h18_70 (ChainAt.cons partL697k18h18_71 (ChainAt.cons partL697k18h18_72 (ChainAt.cons partL697k18h18_73 (ChainAt.cons partL697k18h18_74 (chainL697k18h18_75)))))

private theorem partL697k18h18_89 : entry false policyL697k18h18 18 18 68600 66252 5 1050867 115719 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_90 : entry false policyL697k18h18 18 18 66252 64014 5 1032781 115719 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_91 : entry false policyL697k18h18 18 18 64014 61513 5 1015241 115719 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_92 : entry false policyL697k18h18 18 18 61513 58668 5 995275 115719 1000000 = true := by
  decide +kernel

private theorem partL697k18h18_93 : entry false policyL697k18h18 18 18 58668 53467 4 972060 115719 1000000 = true := by
  decide +kernel

private theorem chainL697k18h18_94 : ChainAt false policyL697k18h18 18 18 53467 115719 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 53467) < 115719)

private theorem chainL697k18h18_91 : ChainAt false policyL697k18h18 18 18 64014 115719 1000000 :=
  ChainAt.cons partL697k18h18_91 (ChainAt.cons partL697k18h18_92 (ChainAt.cons partL697k18h18_93 (chainL697k18h18_94)))

private theorem chainL697k18h18_67 : ChainAt false policyL697k18h18 18 18 68600 83259 1000000 :=
  ChainAt.split (mid:=115719) (ChainAt.cons partL697k18h18_68 (ChainAt.cons partL697k18h18_69 (chainL697k18h18_70))) (ChainAt.cons partL697k18h18_89 (ChainAt.cons partL697k18h18_90 (chainL697k18h18_91)))

private theorem chainL697k18h18_56 : ChainAt false policyL697k18h18 18 18 76327 83259 1000000 :=
  ChainAt.cons partL697k18h18_56 (ChainAt.cons partL697k18h18_57 (ChainAt.cons partL697k18h18_58 (ChainAt.cons partL697k18h18_59 (ChainAt.cons partL697k18h18_60 (ChainAt.cons partL697k18h18_61 (ChainAt.cons partL697k18h18_62 (ChainAt.cons partL697k18h18_63 (ChainAt.cons partL697k18h18_64 (ChainAt.cons partL697k18h18_65 (ChainAt.cons partL697k18h18_66 (chainL697k18h18_67)))))))))))

private theorem chainL697k18h18_12 : ChainAt false policyL697k18h18 18 18 76327 0 1000000 :=
  ChainAt.split (mid:=83259) (chainL697k18h18_13) (chainL697k18h18_56)

private theorem coverL697k18h18 : Covers false policyL697k18h18 18 18 :=
  ChainAt.cons partL697k18h18_0 (ChainAt.cons partL697k18h18_1 (ChainAt.cons partL697k18h18_2 (ChainAt.cons partL697k18h18_3 (ChainAt.cons partL697k18h18_4 (ChainAt.cons partL697k18h18_5 (ChainAt.cons partL697k18h18_6 (ChainAt.cons partL697k18h18_7 (ChainAt.cons partL697k18h18_8 (ChainAt.cons partL697k18h18_9 (ChainAt.cons partL697k18h18_10 (ChainAt.cons partL697k18h18_11 (chainL697k18h18_12))))))))))))

theorem rangeL697k18h18 : Section 697 702 18 18 :=
  section_of (p:=9035) (u:=100982) (P:=43520) coverL697k18h18 tollL697k18h18 gainL697k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
