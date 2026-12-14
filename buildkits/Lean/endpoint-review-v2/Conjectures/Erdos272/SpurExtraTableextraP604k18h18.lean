module

public import Conjectures.Erdos272.SpurExtraForceChain

/-! Refined column bounds for boards 604 to 631, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
open Conjectures.Erdos272.ShortBound.SpurForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP604k18h18 : Mid.Policy := ⟨604, 631, 29, 18, 10257, 98718, false⟩

private theorem gainextraP604k18h18 : WorstPoint.Gram.checkGain false 18 37302 604 28 = true := by
  decide +kernel

private theorem tollextraP604k18h18 : WorstPoint.crestToll policyextraP604k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraP604k18h18_0 : entry false policyextraP604k18h18 18 18 254000 169841 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_1 : entry false policyextraP604k18h18 18 18 169841 146768 4 1652473 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_2 : entry false policyextraP604k18h18 18 18 146768 135359 4 1536415 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_3 : entry false policyextraP604k18h18 18 18 135359 129610 4 1475649 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_4 : entry false policyextraP604k18h18 18 18 129610 126675 4 1444057 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_5 : entry false policyextraP604k18h18 18 18 126675 125057 4 1427659 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_6 : entry false policyextraP604k18h18 18 18 125057 124272 4 1418537 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_7 : entry false policyextraP604k18h18 18 18 124272 117812 4 1414091 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_8 : entry false policyextraP604k18h18 18 18 117812 111995 4 1376953 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_9 : entry false policyextraP604k18h18 18 18 111995 107377 5 1342629 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_10 : entry false policyextraP604k18h18 18 18 107377 103510 5 1314739 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_11 : entry false policyextraP604k18h18 18 18 103510 100658 5 1290921 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_12 : entry false policyextraP604k18h18 18 18 100658 98359 5 1273067 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_13 : entry false policyextraP604k18h18 18 18 98359 96515 5 1258491 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_14 : entry false policyextraP604k18h18 18 18 96515 95256 5 1246677 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_15 : entry false policyextraP604k18h18 18 18 95256 94324 5 1238545 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_16 : entry false policyextraP604k18h18 18 18 94324 93610 5 1232491 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_17 : entry false policyextraP604k18h18 18 18 93610 93066 5 1227833 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_18 : entry false policyextraP604k18h18 18 18 93066 92735 5 1224271 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_19 : entry false policyextraP604k18h18 18 18 92735 92462 5 1222099 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_21 : entry false policyextraP604k18h18 18 18 92462 86323 5 1220305 0 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_22 : entry false policyextraP604k18h18 18 18 86323 82594 5 1179233 0 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_23 : entry false policyextraP604k18h18 18 18 82594 80411 5 1153569 0 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_24 : entry false policyextraP604k18h18 18 18 80411 79112 5 1138275 0 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_25 : entry false policyextraP604k18h18 18 18 79112 78354 5 1129077 0 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_26 : entry false policyextraP604k18h18 18 18 78354 77925 5 1123673 0 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_27 : entry false policyextraP604k18h18 18 18 77925 77655 5 1120603 0 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_29 : entry false policyextraP604k18h18 18 18 77655 74381 5 1118667 0 51545 = true := by
  decide +kernel

private theorem partextraP604k18h18_30 : entry false policyextraP604k18h18 18 18 74381 72516 5 1094917 0 51545 = true := by
  decide +kernel

private theorem partextraP604k18h18_31 : entry false policyextraP604k18h18 18 18 72516 71538 5 1081153 0 51545 = true := by
  decide +kernel

private theorem partextraP604k18h18_32 : entry false policyextraP604k18h18 18 18 71538 70878 5 1073865 0 51545 = true := by
  decide +kernel

private theorem partextraP604k18h18_33 : entry false policyextraP604k18h18 18 18 70878 70448 5 1068919 0 51545 = true := by
  decide +kernel

private theorem partextraP604k18h18_34 : entry false policyextraP604k18h18 18 18 70448 70200 5 1065683 0 51545 = true := by
  decide +kernel

private theorem partextraP604k18h18_36 : entry false policyextraP604k18h18 18 18 70200 63123 4 780555844366 0 25772 = true := by
  decide +kernel

private theorem partextraP604k18h18_37 : entry false policyextraP604k18h18 18 18 63123 53208 4 810815819786 0 25772 = true := by
  decide +kernel

private theorem partextraP604k18h18_38 : entry false policyextraP604k18h18 18 18 53208 39145 4 854059780734 0 25772 = true := by
  decide +kernel

private theorem partextraP604k18h18_39 : entry false policyextraP604k18h18 18 18 39145 19028 4 917227712630 0 25772 = true := by
  decide +kernel

private theorem partextraP604k18h18_40 : entry false policyextraP604k18h18 18 18 19028 0 3 555770 0 25772 = true := by
  decide +kernel

private theorem partextraP604k18h18_41 : entry false policyextraP604k18h18 18 18 70200 66607 4 682093696636 25772 51545 = true := by
  decide +kernel

private theorem partextraP604k18h18_42 : entry false policyextraP604k18h18 18 18 66607 61716 4 697155681242 25772 51545 = true := by
  decide +kernel

private theorem partextraP604k18h18_43 : entry false policyextraP604k18h18 18 18 61716 55028 4 717853658800 25772 51545 = true := by
  decide +kernel

private theorem partextraP604k18h18_44 : entry false policyextraP604k18h18 18 18 55028 45788 4 746529624830 25772 51545 = true := by
  decide +kernel

private theorem partextraP604k18h18_45 : entry false policyextraP604k18h18 18 18 45788 32931 4 786895569824 25772 51545 = true := by
  decide +kernel

private theorem partextraP604k18h18_46 : entry false policyextraP604k18h18 18 18 32931 12710 4 624208 25772 51545 = true := by
  decide +kernel

private theorem chainextraP604k18h18_47 : ChainAt false policyextraP604k18h18 18 18 12710 25772 51545 :=
  ChainAt.close (by decide +kernel : min 51545 (Maple.exteriorCost 12710) < 25772)

private theorem chainextraP604k18h18_46 : ChainAt false policyextraP604k18h18 18 18 32931 25772 51545 :=
  ChainAt.cons partextraP604k18h18_46 (chainextraP604k18h18_47)

private theorem chainextraP604k18h18_35 : ChainAt false policyextraP604k18h18 18 18 70200 0 51545 :=
  ChainAt.split (mid:=25772) (ChainAt.cons partextraP604k18h18_36 (ChainAt.cons partextraP604k18h18_37 (ChainAt.cons partextraP604k18h18_38 (ChainAt.cons partextraP604k18h18_39 (ChainAt.endAt partextraP604k18h18_40))))) (ChainAt.cons partextraP604k18h18_41 (ChainAt.cons partextraP604k18h18_42 (ChainAt.cons partextraP604k18h18_43 (ChainAt.cons partextraP604k18h18_44 (ChainAt.cons partextraP604k18h18_45 (chainextraP604k18h18_46))))))

private theorem partextraP604k18h18_48 : entry false policyextraP604k18h18 18 18 77655 75054 5 1024015 51545 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_49 : entry false policyextraP604k18h18 18 18 75054 73444 5 1001033 51545 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_50 : entry false policyextraP604k18h18 18 18 73444 72478 5 986507 51545 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_51 : entry false policyextraP604k18h18 18 18 72478 71937 5 977675 51545 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_52 : entry false policyextraP604k18h18 18 18 71937 71501 5 972689 51545 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_53 : entry false policyextraP604k18h18 18 18 71501 71205 5 968651 51545 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_54 : entry false policyextraP604k18h18 18 18 71205 70978 5 965897 51545 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_56 : entry false policyextraP604k18h18 18 18 70978 69250 5 963781 51545 77317 = true := by
  decide +kernel

private theorem partextraP604k18h18_57 : entry false policyextraP604k18h18 18 18 69250 68179 5 947489 51545 77317 = true := by
  decide +kernel

private theorem partextraP604k18h18_58 : entry false policyextraP604k18h18 18 18 68179 67361 4 593171530400 51545 77317 = true := by
  decide +kernel

private theorem partextraP604k18h18_59 : entry false policyextraP604k18h18 18 18 67361 66261 4 596553525862 51545 77317 = true := by
  decide +kernel

private theorem partextraP604k18h18_60 : entry false policyextraP604k18h18 18 18 66261 64786 4 601113519648 51545 77317 = true := by
  decide +kernel

private theorem partextraP604k18h18_61 : entry false policyextraP604k18h18 18 18 64786 62765 4 607241511102 51545 77317 = true := by
  decide +kernel

private theorem partextraP604k18h18_62 : entry false policyextraP604k18h18 18 18 62765 60004 4 615673498976 51545 77317 = true := by
  decide +kernel

private theorem partextraP604k18h18_63 : entry false policyextraP604k18h18 18 18 60004 56292 4 627251481556 51545 77317 = true := by
  decide +kernel

private theorem partextraP604k18h18_64 : entry false policyextraP604k18h18 18 18 56292 51151 4 642929456376 51545 77317 = true := by
  decide +kernel

private theorem partextraP604k18h18_65 : entry false policyextraP604k18h18 18 18 51151 44119 4 664859417460 51545 77317 = true := by
  decide +kernel

private theorem partextraP604k18h18_66 : entry false policyextraP604k18h18 18 18 44119 33372 4 658608 51545 77317 = true := by
  decide +kernel

private theorem partextraP604k18h18_67 : entry false policyextraP604k18h18 18 18 33372 13475 4 470712 51545 77317 = true := by
  decide +kernel

private theorem chainextraP604k18h18_68 : ChainAt false policyextraP604k18h18 18 18 13475 51545 77317 :=
  ChainAt.close (by decide +kernel : min 77317 (Maple.exteriorCost 13475) < 51545)

private theorem chainextraP604k18h18_60 : ChainAt false policyextraP604k18h18 18 18 66261 51545 77317 :=
  ChainAt.cons partextraP604k18h18_60 (ChainAt.cons partextraP604k18h18_61 (ChainAt.cons partextraP604k18h18_62 (ChainAt.cons partextraP604k18h18_63 (ChainAt.cons partextraP604k18h18_64 (ChainAt.cons partextraP604k18h18_65 (ChainAt.cons partextraP604k18h18_66 (ChainAt.cons partextraP604k18h18_67 (chainextraP604k18h18_68))))))))

private theorem partextraP604k18h18_69 : entry false policyextraP604k18h18 18 18 70978 68867 5 894179 77317 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_70 : entry false policyextraP604k18h18 18 18 68867 67451 5 870849 77317 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_71 : entry false policyextraP604k18h18 18 18 67451 66532 5 854763 77317 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_72 : entry false policyextraP604k18h18 18 18 66532 65853 5 844119 77317 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_73 : entry false policyextraP604k18h18 18 18 65853 65351 5 836149 77317 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_74 : entry false policyextraP604k18h18 18 18 65351 65045 5 830195 77317 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_75 : entry false policyextraP604k18h18 18 18 65045 64808 5 826539 77317 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_77 : entry false policyextraP604k18h18 18 18 64808 61940 5 469105292798 77317 90203 = true := by
  decide +kernel

private theorem partextraP604k18h18_78 : entry false policyextraP604k18h18 18 18 61940 57898 5 480661268910 77317 90203 = true := by
  decide +kernel

private theorem partextraP604k18h18_79 : entry false policyextraP604k18h18 18 18 57898 52185 5 497061231666 77317 90203 = true := by
  decide +kernel

private theorem partextraP604k18h18_80 : entry false policyextraP604k18h18 18 18 52185 43842 5 520479169354 77317 90203 = true := by
  decide +kernel

private theorem partextraP604k18h18_81 : entry false policyextraP604k18h18 18 18 43842 30918 5 485510 77317 90203 = true := by
  decide +kernel

private theorem chainextraP604k18h18_82 : ChainAt false policyextraP604k18h18 18 18 30918 77317 90203 :=
  ChainAt.close (by decide +kernel : min 90203 (Maple.exteriorCost 30918) < 77317)

private theorem partextraP604k18h18_83 : entry false policyextraP604k18h18 18 18 64808 62880 5 421613195808 90203 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_84 : entry false policyextraP604k18h18 18 18 62880 60133 5 429321176756 90203 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_85 : entry false policyextraP604k18h18 18 18 60133 56251 5 440357147306 90203 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_86 : entry false policyextraP604k18h18 18 18 56251 50437 5 456059099746 90203 103090 = true := by
  decide +kernel

private theorem partextraP604k18h18_87 : entry false policyextraP604k18h18 18 18 50437 41439 5 479811007604 90203 103090 = true := by
  decide +kernel

private theorem chainextraP604k18h18_88 : ChainAt false policyextraP604k18h18 18 18 41439 90203 103090 :=
  ChainAt.close (by decide +kernel : min 103090 (Maple.exteriorCost 41439) < 90203)

private theorem chainextraP604k18h18_76 : ChainAt false policyextraP604k18h18 18 18 64808 77317 103090 :=
  ChainAt.split (mid:=90203) (ChainAt.cons partextraP604k18h18_77 (ChainAt.cons partextraP604k18h18_78 (ChainAt.cons partextraP604k18h18_79 (ChainAt.cons partextraP604k18h18_80 (ChainAt.cons partextraP604k18h18_81 (chainextraP604k18h18_82)))))) (ChainAt.cons partextraP604k18h18_83 (ChainAt.cons partextraP604k18h18_84 (ChainAt.cons partextraP604k18h18_85 (ChainAt.cons partextraP604k18h18_86 (ChainAt.cons partextraP604k18h18_87 (chainextraP604k18h18_88))))))

private theorem chainextraP604k18h18_73 : ChainAt false policyextraP604k18h18 18 18 65853 77317 103090 :=
  ChainAt.cons partextraP604k18h18_73 (ChainAt.cons partextraP604k18h18_74 (ChainAt.cons partextraP604k18h18_75 (chainextraP604k18h18_76)))

private theorem chainextraP604k18h18_55 : ChainAt false policyextraP604k18h18 18 18 70978 51545 103090 :=
  ChainAt.split (mid:=77317) (ChainAt.cons partextraP604k18h18_56 (ChainAt.cons partextraP604k18h18_57 (ChainAt.cons partextraP604k18h18_58 (ChainAt.cons partextraP604k18h18_59 (chainextraP604k18h18_60))))) (ChainAt.cons partextraP604k18h18_69 (ChainAt.cons partextraP604k18h18_70 (ChainAt.cons partextraP604k18h18_71 (ChainAt.cons partextraP604k18h18_72 (chainextraP604k18h18_73)))))

private theorem chainextraP604k18h18_28 : ChainAt false policyextraP604k18h18 18 18 77655 0 103090 :=
  ChainAt.split (mid:=51545) (ChainAt.cons partextraP604k18h18_29 (ChainAt.cons partextraP604k18h18_30 (ChainAt.cons partextraP604k18h18_31 (ChainAt.cons partextraP604k18h18_32 (ChainAt.cons partextraP604k18h18_33 (ChainAt.cons partextraP604k18h18_34 (chainextraP604k18h18_35))))))) (ChainAt.cons partextraP604k18h18_48 (ChainAt.cons partextraP604k18h18_49 (ChainAt.cons partextraP604k18h18_50 (ChainAt.cons partextraP604k18h18_51 (ChainAt.cons partextraP604k18h18_52 (ChainAt.cons partextraP604k18h18_53 (ChainAt.cons partextraP604k18h18_54 (chainextraP604k18h18_55))))))))

private theorem chainextraP604k18h18_27 : ChainAt false policyextraP604k18h18 18 18 77925 0 103090 :=
  ChainAt.cons partextraP604k18h18_27 (chainextraP604k18h18_28)

private theorem partextraP604k18h18_89 : entry false policyextraP604k18h18 18 18 92462 87432 5 1045157 103090 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_90 : entry false policyextraP604k18h18 18 18 87432 83341 5 995485 103090 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_91 : entry false policyextraP604k18h18 18 18 83341 79938 5 952641 103090 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_92 : entry false policyextraP604k18h18 18 18 79938 77146 5 915021 103090 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_93 : entry false policyextraP604k18h18 18 18 77146 74725 5 882585 103090 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_94 : entry false policyextraP604k18h18 18 18 74725 72631 5 853137 103090 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_95 : entry false policyextraP604k18h18 18 18 72631 70869 5 826531 103090 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_96 : entry false policyextraP604k18h18 18 18 70869 69167 5 803221 103090 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_97 : entry false policyextraP604k18h18 18 18 69167 67652 5 779797 103090 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_98 : entry false policyextraP604k18h18 18 18 67652 66319 5 758107 103090 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_99 : entry false policyextraP604k18h18 18 18 66319 65045 5 738287 103090 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_100 : entry false policyextraP604k18h18 18 18 65045 63787 5 718621 103090 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_101 : entry false policyextraP604k18h18 18 18 63787 62541 5 698425 103090 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_102 : entry false policyextraP604k18h18 18 18 62541 61341 5 677565 103090 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_103 : entry false policyextraP604k18h18 18 18 61341 60131 5 656553 103090 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_104 : entry false policyextraP604k18h18 18 18 60131 58910 5 634311 103090 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_105 : entry false policyextraP604k18h18 18 18 58910 57030 5 610618 103090 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_106 : entry false policyextraP604k18h18 18 18 57030 53194 5 571110 103090 1000000 = true := by
  decide +kernel

private theorem partextraP604k18h18_107 : entry false policyextraP604k18h18 18 18 53194 44265 5 420974893632 103090 1000000 = true := by
  decide +kernel

private theorem chainextraP604k18h18_108 : ChainAt false policyextraP604k18h18 18 18 44265 103090 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 44265) < 103090)

private theorem chainextraP604k18h18_95 : ChainAt false policyextraP604k18h18 18 18 72631 103090 1000000 :=
  ChainAt.cons partextraP604k18h18_95 (ChainAt.cons partextraP604k18h18_96 (ChainAt.cons partextraP604k18h18_97 (ChainAt.cons partextraP604k18h18_98 (ChainAt.cons partextraP604k18h18_99 (ChainAt.cons partextraP604k18h18_100 (ChainAt.cons partextraP604k18h18_101 (ChainAt.cons partextraP604k18h18_102 (ChainAt.cons partextraP604k18h18_103 (ChainAt.cons partextraP604k18h18_104 (ChainAt.cons partextraP604k18h18_105 (ChainAt.cons partextraP604k18h18_106 (ChainAt.cons partextraP604k18h18_107 (chainextraP604k18h18_108)))))))))))))

private theorem chainextraP604k18h18_20 : ChainAt false policyextraP604k18h18 18 18 92462 0 1000000 :=
  ChainAt.split (mid:=103090) (ChainAt.cons partextraP604k18h18_21 (ChainAt.cons partextraP604k18h18_22 (ChainAt.cons partextraP604k18h18_23 (ChainAt.cons partextraP604k18h18_24 (ChainAt.cons partextraP604k18h18_25 (ChainAt.cons partextraP604k18h18_26 (chainextraP604k18h18_27))))))) (ChainAt.cons partextraP604k18h18_89 (ChainAt.cons partextraP604k18h18_90 (ChainAt.cons partextraP604k18h18_91 (ChainAt.cons partextraP604k18h18_92 (ChainAt.cons partextraP604k18h18_93 (ChainAt.cons partextraP604k18h18_94 (chainextraP604k18h18_95)))))))

private theorem chainextraP604k18h18_13 : ChainAt false policyextraP604k18h18 18 18 98359 0 1000000 :=
  ChainAt.cons partextraP604k18h18_13 (ChainAt.cons partextraP604k18h18_14 (ChainAt.cons partextraP604k18h18_15 (ChainAt.cons partextraP604k18h18_16 (ChainAt.cons partextraP604k18h18_17 (ChainAt.cons partextraP604k18h18_18 (ChainAt.cons partextraP604k18h18_19 (chainextraP604k18h18_20)))))))

private theorem coverextraP604k18h18 : Covers false policyextraP604k18h18 18 18 :=
  ChainAt.cons partextraP604k18h18_0 (ChainAt.cons partextraP604k18h18_1 (ChainAt.cons partextraP604k18h18_2 (ChainAt.cons partextraP604k18h18_3 (ChainAt.cons partextraP604k18h18_4 (ChainAt.cons partextraP604k18h18_5 (ChainAt.cons partextraP604k18h18_6 (ChainAt.cons partextraP604k18h18_7 (ChainAt.cons partextraP604k18h18_8 (ChainAt.cons partextraP604k18h18_9 (ChainAt.cons partextraP604k18h18_10 (ChainAt.cons partextraP604k18h18_11 (ChainAt.cons partextraP604k18h18_12 (chainextraP604k18h18_13)))))))))))))

theorem rangeextraP604k18h18 : Section false 604 631 18 18 :=
  section_of (k:=18) (H:=18) (N:=604) (M:=631) (p:=10257) (u:=98718) (P:=37302) coverextraP604k18h18 tollextraP604k18h18 gainextraP604k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
