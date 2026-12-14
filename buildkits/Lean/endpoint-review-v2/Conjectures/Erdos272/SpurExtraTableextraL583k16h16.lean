module

public import Conjectures.Erdos272.SpurExtraLiteChain

/-! Refined column bounds for boards 583 to 589, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL583k16h16 : Mid.Policy := ⟨583, 589, 29, 16, 9582, 101111, false⟩

private theorem gainextraL583k16h16 : WorstPoint.Gram.checkGain true 15 37052 583 7 = true := by
  decide +kernel

private theorem tollextraL583k16h16 : WorstPoint.crestToll policyextraL583k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraL583k16h16_0 : entry false policyextraL583k16h16 16 16 254000 158711 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_1 : entry false policyextraL583k16h16 16 16 158711 138285 4 1597543 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_2 : entry false policyextraL583k16h16 16 16 138285 126545 4 1491469 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_3 : entry false policyextraL583k16h16 16 16 126545 119655 4 1426929 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_4 : entry false policyextraL583k16h16 16 16 119655 107701 4 1387649 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_5 : entry false policyextraL583k16h16 16 16 107701 97655 4 1316715 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_6 : entry false policyextraL583k16h16 16 16 97655 90392 4 1253993 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_7 : entry false policyextraL583k16h16 16 16 90392 85189 4 1206613 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_8 : entry false policyextraL583k16h16 16 16 85189 81616 4 1171489 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_9 : entry false policyextraL583k16h16 16 16 81616 79127 4 1146743 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_10 : entry false policyextraL583k16h16 16 16 79127 77532 4 1129183 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_11 : entry false policyextraL583k16h16 16 16 77532 76384 4 1117785 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_12 : entry false policyextraL583k16h16 16 16 76384 75650 4 1109509 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_13 : entry false policyextraL583k16h16 16 16 75650 75130 4 1104183 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_14 : entry false policyextraL583k16h16 16 16 75130 74810 4 1100397 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_15 : entry false policyextraL583k16h16 16 16 74810 74522 4 1098059 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_17 : entry false policyextraL583k16h16 16 16 74522 69622 4 1095951 0 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_18 : entry false policyextraL583k16h16 16 16 69622 66992 4 1059441 0 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_19 : entry false policyextraL583k16h16 16 16 66992 65599 4 1039315 0 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_20 : entry false policyextraL583k16h16 16 16 65599 64778 4 1028495 0 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_21 : entry false policyextraL583k16h16 16 16 64778 64402 4 1022063 0 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_23 : entry false policyextraL583k16h16 16 16 64402 61772 4 1019103 0 40549 = true := by
  decide +kernel

private theorem partextraL583k16h16_24 : entry false policyextraL583k16h16 16 16 61772 60255 4 998161 0 40549 = true := by
  decide +kernel

private theorem partextraL583k16h16_25 : entry false policyextraL583k16h16 16 16 60255 59337 5 985877 0 40549 = true := by
  decide +kernel

private theorem partextraL583k16h16_26 : entry false policyextraL583k16h16 16 16 59337 58600 5 978369 0 40549 = true := by
  decide +kernel

private theorem partextraL583k16h16_27 : entry false policyextraL583k16h16 16 16 58600 58151 5 972299 0 40549 = true := by
  decide +kernel

private theorem partextraL583k16h16_28 : entry false policyextraL583k16h16 16 16 58151 57841 5 968583 0 40549 = true := by
  decide +kernel

private theorem partextraL583k16h16_29 : entry false policyextraL583k16h16 16 16 57841 57614 5 966009 0 40549 = true := by
  decide +kernel

private theorem partextraL583k16h16_31 : entry false policyextraL583k16h16 16 16 57614 55834 5 964119 0 20274 = true := by
  decide +kernel

private theorem partextraL583k16h16_32 : entry false policyextraL583k16h16 16 16 55834 54471 5 949171 0 20274 = true := by
  decide +kernel

private theorem partextraL583k16h16_33 : entry false policyextraL583k16h16 16 16 54471 52654 4 860413797974 0 20274 = true := by
  decide +kernel

private theorem partextraL583k16h16_34 : entry false policyextraL583k16h16 16 16 52654 49681 4 868477790336 0 20274 = true := by
  decide +kernel

private theorem partextraL583k16h16_35 : entry false policyextraL583k16h16 16 16 49681 44649 4 881753777322 0 20274 = true := by
  decide +kernel

private theorem partextraL583k16h16_36 : entry false policyextraL583k16h16 16 16 44649 36187 4 904451753664 0 20274 = true := by
  decide +kernel

private theorem partextraL583k16h16_37 : entry false policyextraL583k16h16 16 16 36187 21778 4 943295708210 0 20274 = true := by
  decide +kernel

private theorem partextraL583k16h16_38 : entry false policyextraL583k16h16 16 16 21778 0 3 594296 0 20274 = true := by
  decide +kernel

private theorem partextraL583k16h16_39 : entry false policyextraL583k16h16 16 16 57614 55938 5 917061 20274 40549 = true := by
  decide +kernel

private theorem partextraL583k16h16_40 : entry false policyextraL583k16h16 16 16 55938 54645 5 901557 20274 40549 = true := by
  decide +kernel

private theorem partextraL583k16h16_41 : entry false policyextraL583k16h16 16 16 54645 53661 5 889401 20274 40549 = true := by
  decide +kernel

private theorem partextraL583k16h16_42 : entry false policyextraL583k16h16 16 16 53661 52191 4 785369665398 20274 40549 = true := by
  decide +kernel

private theorem partextraL583k16h16_43 : entry false policyextraL583k16h16 16 16 52191 49708 4 791817657650 20274 40549 = true := by
  decide +kernel

private theorem partextraL583k16h16_44 : entry false policyextraL583k16h16 16 16 49708 45590 4 802759644038 20274 40549 = true := by
  decide +kernel

private theorem partextraL583k16h16_45 : entry false policyextraL583k16h16 16 16 45590 38756 4 821053619850 20274 40549 = true := by
  decide +kernel

private theorem partextraL583k16h16_46 : entry false policyextraL583k16h16 16 16 38756 27122 4 851835574282 20274 40549 = true := by
  decide +kernel

private theorem partextraL583k16h16_47 : entry false policyextraL583k16h16 16 16 27122 5458 4 567430 20274 40549 = true := by
  decide +kernel

private theorem chainextraL583k16h16_48 : ChainAt false policyextraL583k16h16 16 16 5458 20274 40549 :=
  ChainAt.close (by decide +kernel : min 40549 (Maple.exteriorCost 5458) < 20274)

private theorem chainextraL583k16h16_30 : ChainAt false policyextraL583k16h16 16 16 57614 0 40549 :=
  ChainAt.split (mid:=20274) (ChainAt.cons partextraL583k16h16_31 (ChainAt.cons partextraL583k16h16_32 (ChainAt.cons partextraL583k16h16_33 (ChainAt.cons partextraL583k16h16_34 (ChainAt.cons partextraL583k16h16_35 (ChainAt.cons partextraL583k16h16_36 (ChainAt.cons partextraL583k16h16_37 (ChainAt.endAt partextraL583k16h16_38)))))))) (ChainAt.cons partextraL583k16h16_39 (ChainAt.cons partextraL583k16h16_40 (ChainAt.cons partextraL583k16h16_41 (ChainAt.cons partextraL583k16h16_42 (ChainAt.cons partextraL583k16h16_43 (ChainAt.cons partextraL583k16h16_44 (ChainAt.cons partextraL583k16h16_45 (ChainAt.cons partextraL583k16h16_46 (ChainAt.cons partextraL583k16h16_47 (chainextraL583k16h16_48))))))))))

private theorem chainextraL583k16h16_27 : ChainAt false policyextraL583k16h16 16 16 58600 0 40549 :=
  ChainAt.cons partextraL583k16h16_27 (ChainAt.cons partextraL583k16h16_28 (ChainAt.cons partextraL583k16h16_29 (chainextraL583k16h16_30)))

private theorem partextraL583k16h16_49 : entry false policyextraL583k16h16 16 16 64402 62391 4 929267 40549 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_50 : entry false policyextraL583k16h16 16 16 62391 60916 5 909989 40549 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_51 : entry false policyextraL583k16h16 16 16 60916 59737 5 895557 40549 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_52 : entry false policyextraL583k16h16 16 16 59737 58883 5 883835 40549 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_53 : entry false policyextraL583k16h16 16 16 58883 58167 5 875235 40549 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_54 : entry false policyextraL583k16h16 16 16 58167 57653 5 867951 40549 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_55 : entry false policyextraL583k16h16 16 16 57653 57252 5 862681 40549 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_56 : entry false policyextraL583k16h16 16 16 57252 56823 5 858545 40549 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_57 : entry false policyextraL583k16h16 16 16 56823 56550 5 854095 40549 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_59 : entry false policyextraL583k16h16 16 16 56550 54832 5 851249 40549 60824 = true := by
  decide +kernel

private theorem partextraL583k16h16_60 : entry false policyextraL583k16h16 16 16 54832 53417 5 833095 40549 60824 = true := by
  decide +kernel

private theorem partextraL583k16h16_61 : entry false policyextraL583k16h16 16 16 53417 52371 5 817805 40549 60824 = true := by
  decide +kernel

private theorem partextraL583k16h16_62 : entry false policyextraL583k16h16 16 16 52371 50776 4 713133519426 40549 60824 = true := by
  decide +kernel

private theorem partextraL583k16h16_63 : entry false policyextraL583k16h16 16 16 50776 48160 4 720061508438 40549 60824 = true := by
  decide +kernel

private theorem partextraL583k16h16_64 : entry false policyextraL583k16h16 16 16 48160 43779 4 731479489440 40549 60824 = true := by
  decide +kernel

private theorem partextraL583k16h16_65 : entry false policyextraL583k16h16 16 16 43779 36323 4 750765454450 40549 60824 = true := by
  decide +kernel

private theorem partextraL583k16h16_66 : entry false policyextraL583k16h16 16 16 36323 23309 4 784067382344 40549 60824 = true := by
  decide +kernel

private theorem partextraL583k16h16_67 : entry false policyextraL583k16h16 16 16 23309 0 3 319894 40549 60824 = true := by
  decide +kernel

private theorem partextraL583k16h16_68 : entry false policyextraL583k16h16 16 16 56550 54091 5 783683 60824 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_69 : entry false policyextraL583k16h16 16 16 54091 51975 5 753075 60824 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_70 : entry false policyextraL583k16h16 16 16 51975 50094 5 725489 60824 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_71 : entry false policyextraL583k16h16 16 16 50094 47280 4 645807345660 60824 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_72 : entry false policyextraL583k16h16 16 16 47280 42543 4 657957317164 60824 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_73 : entry false policyextraL583k16h16 16 16 42543 34248 4 678597261294 60824 81099 = true := by
  decide +kernel

private theorem partextraL583k16h16_74 : entry false policyextraL583k16h16 16 16 34248 15247 4 401646 60824 81099 = true := by
  decide +kernel

private theorem chainextraL583k16h16_75 : ChainAt false policyextraL583k16h16 16 16 15247 60824 81099 :=
  ChainAt.close (by decide +kernel : min 81099 (Maple.exteriorCost 15247) < 60824)

private theorem chainextraL583k16h16_58 : ChainAt false policyextraL583k16h16 16 16 56550 40549 81099 :=
  ChainAt.split (mid:=60824) (ChainAt.cons partextraL583k16h16_59 (ChainAt.cons partextraL583k16h16_60 (ChainAt.cons partextraL583k16h16_61 (ChainAt.cons partextraL583k16h16_62 (ChainAt.cons partextraL583k16h16_63 (ChainAt.cons partextraL583k16h16_64 (ChainAt.cons partextraL583k16h16_65 (ChainAt.cons partextraL583k16h16_66 (ChainAt.endAt partextraL583k16h16_67))))))))) (ChainAt.cons partextraL583k16h16_68 (ChainAt.cons partextraL583k16h16_69 (ChainAt.cons partextraL583k16h16_70 (ChainAt.cons partextraL583k16h16_71 (ChainAt.cons partextraL583k16h16_72 (ChainAt.cons partextraL583k16h16_73 (ChainAt.cons partextraL583k16h16_74 (chainextraL583k16h16_75))))))))

private theorem chainextraL583k16h16_53 : ChainAt false policyextraL583k16h16 16 16 58883 40549 81099 :=
  ChainAt.cons partextraL583k16h16_53 (ChainAt.cons partextraL583k16h16_54 (ChainAt.cons partextraL583k16h16_55 (ChainAt.cons partextraL583k16h16_56 (ChainAt.cons partextraL583k16h16_57 (chainextraL583k16h16_58)))))

private theorem chainextraL583k16h16_22 : ChainAt false policyextraL583k16h16 16 16 64402 0 81099 :=
  ChainAt.split (mid:=40549) (ChainAt.cons partextraL583k16h16_23 (ChainAt.cons partextraL583k16h16_24 (ChainAt.cons partextraL583k16h16_25 (ChainAt.cons partextraL583k16h16_26 (chainextraL583k16h16_27))))) (ChainAt.cons partextraL583k16h16_49 (ChainAt.cons partextraL583k16h16_50 (ChainAt.cons partextraL583k16h16_51 (ChainAt.cons partextraL583k16h16_52 (chainextraL583k16h16_53)))))

private theorem partextraL583k16h16_76 : entry false policyextraL583k16h16 16 16 74522 70612 4 921097 81099 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_77 : entry false policyextraL583k16h16 16 16 70612 67704 4 878455 81099 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_78 : entry false policyextraL583k16h16 16 16 67704 65479 4 845007 81099 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_79 : entry false policyextraL583k16h16 16 16 65479 63298 5 818259 81099 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_80 : entry false policyextraL583k16h16 16 16 63298 61085 5 790927 81099 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_81 : entry false policyextraL583k16h16 16 16 61085 58738 5 761915 81099 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_82 : entry false policyextraL583k16h16 16 16 58738 56290 5 729515 81099 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_83 : entry false policyextraL583k16h16 16 16 56290 53643 5 693605 81099 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_84 : entry false policyextraL583k16h16 16 16 53643 50587 5 651797 81099 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_85 : entry false policyextraL583k16h16 16 16 50587 46860 5 598529 81099 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_86 : entry false policyextraL583k16h16 16 16 46860 40334 4 583159106114 81099 1000000 = true := by
  decide +kernel

private theorem partextraL583k16h16_87 : entry false policyextraL583k16h16 16 16 40334 22784 4 611330928724 81099 1000000 = true := by
  decide +kernel

private theorem chainextraL583k16h16_88 : ChainAt false policyextraL583k16h16 16 16 22784 81099 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 22784) < 81099)

private theorem chainextraL583k16h16_86 : ChainAt false policyextraL583k16h16 16 16 46860 81099 1000000 :=
  ChainAt.cons partextraL583k16h16_86 (ChainAt.cons partextraL583k16h16_87 (chainextraL583k16h16_88))

private theorem chainextraL583k16h16_16 : ChainAt false policyextraL583k16h16 16 16 74522 0 1000000 :=
  ChainAt.split (mid:=81099) (ChainAt.cons partextraL583k16h16_17 (ChainAt.cons partextraL583k16h16_18 (ChainAt.cons partextraL583k16h16_19 (ChainAt.cons partextraL583k16h16_20 (ChainAt.cons partextraL583k16h16_21 (chainextraL583k16h16_22)))))) (ChainAt.cons partextraL583k16h16_76 (ChainAt.cons partextraL583k16h16_77 (ChainAt.cons partextraL583k16h16_78 (ChainAt.cons partextraL583k16h16_79 (ChainAt.cons partextraL583k16h16_80 (ChainAt.cons partextraL583k16h16_81 (ChainAt.cons partextraL583k16h16_82 (ChainAt.cons partextraL583k16h16_83 (ChainAt.cons partextraL583k16h16_84 (ChainAt.cons partextraL583k16h16_85 (chainextraL583k16h16_86)))))))))))

private theorem chainextraL583k16h16_13 : ChainAt false policyextraL583k16h16 16 16 75650 0 1000000 :=
  ChainAt.cons partextraL583k16h16_13 (ChainAt.cons partextraL583k16h16_14 (ChainAt.cons partextraL583k16h16_15 (chainextraL583k16h16_16)))

private theorem coverextraL583k16h16 : Covers false policyextraL583k16h16 16 16 :=
  ChainAt.cons partextraL583k16h16_0 (ChainAt.cons partextraL583k16h16_1 (ChainAt.cons partextraL583k16h16_2 (ChainAt.cons partextraL583k16h16_3 (ChainAt.cons partextraL583k16h16_4 (ChainAt.cons partextraL583k16h16_5 (ChainAt.cons partextraL583k16h16_6 (ChainAt.cons partextraL583k16h16_7 (ChainAt.cons partextraL583k16h16_8 (ChainAt.cons partextraL583k16h16_9 (ChainAt.cons partextraL583k16h16_10 (ChainAt.cons partextraL583k16h16_11 (ChainAt.cons partextraL583k16h16_12 (chainextraL583k16h16_13)))))))))))))

theorem rangeextraL583k16h16 : Section 583 589 16 16 :=
  section_of (k:=16) (H:=16) (N:=583) (M:=589) (p:=9582) (u:=101111) (P:=37052) coverextraL583k16h16 tollextraL583k16h16 gainextraL583k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
