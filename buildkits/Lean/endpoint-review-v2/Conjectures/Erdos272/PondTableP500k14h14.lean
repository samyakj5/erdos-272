module

public import Conjectures.Erdos272.PondForceChain

/-! Refined column bounds for boards 500 to 518, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP500k14h14 : Mid.Policy := ⟨500, 518, 37, 14, 10365, 96823, false⟩

private theorem gainP500k14h14 : WorstPoint.Gram.checkGain false 14 27626 500 19 = true := by
  decide +kernel

private theorem tollP500k14h14 : WorstPoint.crestToll policyP500k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP500k14h14_0 : entry false policyP500k14h14 14 14 254000 245765 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partP500k14h14_1 : entry false policyP500k14h14 14 14 245765 239423 2 1987989 0 1000000 = true := by
  decide +kernel

private theorem partP500k14h14_2 : entry false policyP500k14h14 14 14 239423 233456 2 1962237 0 1000000 = true := by
  decide +kernel

private theorem partP500k14h14_3 : entry false policyP500k14h14 14 14 233456 229486 2 1937693 0 1000000 = true := by
  decide +kernel

private theorem partP500k14h14_4 : entry false policyP500k14h14 14 14 229486 226629 2 1921189 0 1000000 = true := by
  decide +kernel

private theorem partP500k14h14_5 : entry false policyP500k14h14 14 14 226629 224282 2 1909225 0 1000000 = true := by
  decide +kernel

private theorem partP500k14h14_6 : entry false policyP500k14h14 14 14 224282 222349 2 1899339 0 1000000 = true := by
  decide +kernel

private theorem partP500k14h14_8 : entry false policyP500k14h14 14 14 222349 204962 3 1891157 0 333714 = true := by
  decide +kernel

private theorem partP500k14h14_9 : entry false policyP500k14h14 14 14 204962 196086 3 1815911 0 333714 = true := by
  decide +kernel

private theorem partP500k14h14_10 : entry false policyP500k14h14 14 14 196086 191813 3 1776265 0 333714 = true := by
  decide +kernel

private theorem partP500k14h14_11 : entry false policyP500k14h14 14 14 191813 189087 3 1756861 0 333714 = true := by
  decide +kernel

private theorem partP500k14h14_13 : entry false policyP500k14h14 14 14 189087 176083 3 1744367 0 166857 = true := by
  decide +kernel

private theorem partP500k14h14_14 : entry false policyP500k14h14 14 14 176083 163430 3 1683491 0 166857 = true := by
  decide +kernel

private theorem partP500k14h14_15 : entry false policyP500k14h14 14 14 163430 154023 3 1622061 0 166857 = true := by
  decide +kernel

private theorem partP500k14h14_16 : entry false policyP500k14h14 14 14 154023 147406 3 1574833 0 166857 = true := by
  decide +kernel

private theorem partP500k14h14_17 : entry false policyP500k14h14 14 14 147406 142202 3 1540741 0 166857 = true := by
  decide +kernel

private theorem partP500k14h14_18 : entry false policyP500k14h14 14 14 142202 138306 3 1513389 0 166857 = true := by
  decide +kernel

private theorem partP500k14h14_19 : entry false policyP500k14h14 14 14 138306 135273 3 1492583 0 166857 = true := by
  decide +kernel

private theorem partP500k14h14_20 : entry false policyP500k14h14 14 14 135273 133477 3 1476181 0 166857 = true := by
  decide +kernel

private theorem partP500k14h14_21 : entry false policyP500k14h14 14 14 133477 131508 3 1466383 0 166857 = true := by
  decide +kernel

private theorem partP500k14h14_23 : entry false policyP500k14h14 14 14 131508 118601 3 1455563 0 83428 = true := by
  decide +kernel

private theorem partP500k14h14_24 : entry false policyP500k14h14 14 14 118601 104568 4 1382541 0 83428 = true := by
  decide +kernel

private theorem partP500k14h14_25 : entry false policyP500k14h14 14 14 104568 89735 4 1298481 0 83428 = true := by
  decide +kernel

private theorem partP500k14h14_26 : entry false policyP500k14h14 14 14 89735 77726 4 1203235 0 83428 = true := by
  decide +kernel

private theorem partP500k14h14_27 : entry false policyP500k14h14 14 14 77726 69004 4 1120177 0 83428 = true := by
  decide +kernel

private theorem partP500k14h14_28 : entry false policyP500k14h14 14 14 69004 62497 4 1055747 0 83428 = true := by
  decide +kernel

private theorem partP500k14h14_29 : entry false policyP500k14h14 14 14 62497 58012 4 1004977 0 83428 = true := by
  decide +kernel

private theorem partP500k14h14_30 : entry false policyP500k14h14 14 14 58012 55133 4 968429 0 83428 = true := by
  decide +kernel

private theorem partP500k14h14_31 : entry false policyP500k14h14 14 14 55133 53439 4 944219 0 83428 = true := by
  decide +kernel

private theorem partP500k14h14_33 : entry false policyP500k14h14 14 14 53439 48248 4 929677 0 41714 = true := by
  decide +kernel

private theorem partP500k14h14_34 : entry false policyP500k14h14 14 14 48248 44897 4 883619 0 41714 = true := by
  decide +kernel

private theorem partP500k14h14_35 : entry false policyP500k14h14 14 14 44897 42824 4 852559 0 41714 = true := by
  decide +kernel

private theorem partP500k14h14_37 : entry false policyP500k14h14 14 14 42824 40000 4 832761 0 20857 = true := by
  decide +kernel

private theorem partP500k14h14_38 : entry false policyP500k14h14 14 14 40000 38186 4 805003 0 20857 = true := by
  decide +kernel

private theorem partP500k14h14_40 : entry false policyP500k14h14 14 14 38186 36404 4 786651 0 10428 = true := by
  decide +kernel

private theorem partP500k14h14_42 : entry false policyP500k14h14 14 14 36404 34172 4 927817696010 0 5214 = true := by
  decide +kernel

private theorem partP500k14h14_43 : entry false policyP500k14h14 14 14 34172 29743 4 938117682544 0 5214 = true := by
  decide +kernel

private theorem partP500k14h14_44 : entry false policyP500k14h14 14 14 29743 20945 4 958739653586 0 5214 = true := by
  decide +kernel

private theorem partP500k14h14_45 : entry false policyP500k14h14 14 14 20945 2769 4 1000459584354 0 5214 = true := by
  decide +kernel

private theorem partP500k14h14_46 : entry false policyP500k14h14 14 14 2769 0 2 215486 0 5214 = true := by
  decide +kernel

private theorem partP500k14h14_47 : entry false policyP500k14h14 14 14 36404 34011 4 907281658142 5214 10428 = true := by
  decide +kernel

private theorem partP500k14h14_48 : entry false policyP500k14h14 14 14 34011 29292 4 918283642634 5214 10428 = true := by
  decide +kernel

private theorem partP500k14h14_49 : entry false policyP500k14h14 14 14 29292 19873 4 940187609120 5214 10428 = true := by
  decide +kernel

private theorem partP500k14h14_50 : entry false policyP500k14h14 14 14 19873 337 4 984767525900 5214 10428 = true := by
  decide +kernel

private theorem chainP500k14h14_51 : ChainAt false policyP500k14h14 14 14 337 5214 10428 :=
  ChainAt.close (by decide +kernel : min 10428 (Maple.exteriorCost 337) < 5214)

private theorem chainP500k14h14_41 : ChainAt false policyP500k14h14 14 14 36404 0 10428 :=
  ChainAt.split (mid:=5214) (ChainAt.cons partP500k14h14_42 (ChainAt.cons partP500k14h14_43 (ChainAt.cons partP500k14h14_44 (ChainAt.cons partP500k14h14_45 (ChainAt.endAt partP500k14h14_46))))) (ChainAt.cons partP500k14h14_47 (ChainAt.cons partP500k14h14_48 (ChainAt.cons partP500k14h14_49 (ChainAt.cons partP500k14h14_50 (chainP500k14h14_51)))))

private theorem partP500k14h14_52 : entry false policyP500k14h14 14 14 38186 36290 4 752485 10428 20857 = true := by
  decide +kernel

private theorem partP500k14h14_54 : entry false policyP500k14h14 14 14 36290 33645 4 887325618624 10428 15642 = true := by
  decide +kernel

private theorem partP500k14h14_55 : entry false policyP500k14h14 14 14 33645 28394 4 899447600086 10428 15642 = true := by
  decide +kernel

private theorem partP500k14h14_56 : entry false policyP500k14h14 14 14 28394 17869 4 923769558982 10428 15642 = true := by
  decide +kernel

private theorem partP500k14h14_57 : entry false policyP500k14h14 14 14 17869 0 3 1024147500464 10428 15642 = true := by
  decide +kernel

private theorem partP500k14h14_58 : entry false policyP500k14h14 14 14 36290 33448 4 866905578824 15642 20857 = true := by
  decide +kernel

private theorem partP500k14h14_59 : entry false policyP500k14h14 14 14 33448 27819 4 879885557270 15642 20857 = true := by
  decide +kernel

private theorem partP500k14h14_60 : entry false policyP500k14h14 14 14 27819 16446 4 905883508688 15642 20857 = true := by
  decide +kernel

private theorem partP500k14h14_61 : entry false policyP500k14h14 14 14 16446 0 3 1010211419294 15642 20857 = true := by
  decide +kernel

private theorem chainP500k14h14_53 : ChainAt false policyP500k14h14 14 14 36290 10428 20857 :=
  ChainAt.split (mid:=15642) (ChainAt.cons partP500k14h14_54 (ChainAt.cons partP500k14h14_55 (ChainAt.cons partP500k14h14_56 (ChainAt.endAt partP500k14h14_57)))) (ChainAt.cons partP500k14h14_58 (ChainAt.cons partP500k14h14_59 (ChainAt.cons partP500k14h14_60 (ChainAt.endAt partP500k14h14_61))))

private theorem chainP500k14h14_39 : ChainAt false policyP500k14h14 14 14 38186 0 20857 :=
  ChainAt.split (mid:=10428) (ChainAt.cons partP500k14h14_40 (chainP500k14h14_41)) (ChainAt.cons partP500k14h14_52 (chainP500k14h14_53))

private theorem partP500k14h14_62 : entry false policyP500k14h14 14 14 42824 38799 4 767873 20857 41714 = true := by
  decide +kernel

private theorem partP500k14h14_63 : entry false policyP500k14h14 14 14 38799 36262 4 721747 20857 41714 = true := by
  decide +kernel

private theorem partP500k14h14_64 : entry false policyP500k14h14 14 14 36262 34637 4 690979 20857 41714 = true := by
  decide +kernel

private theorem partP500k14h14_66 : entry false policyP500k14h14 14 14 34637 30886 4 854047524520 20857 31285 = true := by
  decide +kernel

private theorem partP500k14h14_67 : entry false policyP500k14h14 14 14 30886 23510 4 871211491562 20857 31285 = true := by
  decide +kernel

private theorem partP500k14h14_68 : entry false policyP500k14h14 14 14 23510 8528 4 905463411572 20857 31285 = true := by
  decide +kernel

private theorem chainP500k14h14_69 : ChainAt false policyP500k14h14 14 14 8528 20857 31285 :=
  ChainAt.close (by decide +kernel : min 31285 (Maple.exteriorCost 8528) < 20857)

private theorem chainP500k14h14_66 : ChainAt false policyP500k14h14 14 14 34637 20857 31285 :=
  ChainAt.cons partP500k14h14_66 (ChainAt.cons partP500k14h14_67 (ChainAt.cons partP500k14h14_68 (chainP500k14h14_69)))

private theorem partP500k14h14_70 : entry false policyP500k14h14 14 14 34637 30050 4 813441435832 31285 41714 = true := by
  decide +kernel

private theorem partP500k14h14_71 : entry false policyP500k14h14 14 14 30050 20864 4 834299386054 31285 41714 = true := by
  decide +kernel

private theorem partP500k14h14_72 : entry false policyP500k14h14 14 14 20864 593 4 363306 31285 41714 = true := by
  decide +kernel

private theorem chainP500k14h14_73 : ChainAt false policyP500k14h14 14 14 593 31285 41714 :=
  ChainAt.close (by decide +kernel : min 41714 (Maple.exteriorCost 593) < 31285)

private theorem chainP500k14h14_70 : ChainAt false policyP500k14h14 14 14 34637 31285 41714 :=
  ChainAt.cons partP500k14h14_70 (ChainAt.cons partP500k14h14_71 (ChainAt.cons partP500k14h14_72 (chainP500k14h14_73)))

private theorem chainP500k14h14_65 : ChainAt false policyP500k14h14 14 14 34637 20857 41714 :=
  ChainAt.split (mid:=31285) (chainP500k14h14_66) (chainP500k14h14_70)

private theorem chainP500k14h14_36 : ChainAt false policyP500k14h14 14 14 42824 0 41714 :=
  ChainAt.split (mid:=20857) (ChainAt.cons partP500k14h14_37 (ChainAt.cons partP500k14h14_38 (chainP500k14h14_39))) (ChainAt.cons partP500k14h14_62 (ChainAt.cons partP500k14h14_63 (ChainAt.cons partP500k14h14_64 (chainP500k14h14_65))))

private theorem partP500k14h14_74 : entry false policyP500k14h14 14 14 53439 46077 4 815253 41714 83428 = true := by
  decide +kernel

private theorem partP500k14h14_75 : entry false policyP500k14h14 14 14 46077 41674 4 729117 41714 83428 = true := by
  decide +kernel

private theorem partP500k14h14_76 : entry false policyP500k14h14 14 14 41674 39000 4 671553 41714 83428 = true := by
  decide +kernel

private theorem partP500k14h14_77 : entry false policyP500k14h14 14 14 39000 37197 4 633635 41714 83428 = true := by
  decide +kernel

private theorem partP500k14h14_78 : entry false policyP500k14h14 14 14 37197 35288 4 606503 41714 83428 = true := by
  decide +kernel

private theorem partP500k14h14_79 : entry false policyP500k14h14 14 14 35288 33598 4 576135 41714 83428 = true := by
  decide +kernel

private theorem partP500k14h14_80 : entry false policyP500k14h14 14 14 33598 31507 4 547576 41714 83428 = true := by
  decide +kernel

private theorem partP500k14h14_81 : entry false policyP500k14h14 14 14 31507 25786 4 509570 41714 83428 = true := by
  decide +kernel

private theorem partP500k14h14_82 : entry false policyP500k14h14 14 14 25786 10189 4 381386 41714 83428 = true := by
  decide +kernel

private theorem chainP500k14h14_83 : ChainAt false policyP500k14h14 14 14 10189 41714 83428 :=
  ChainAt.close (by decide +kernel : min 83428 (Maple.exteriorCost 10189) < 41714)

private theorem chainP500k14h14_82 : ChainAt false policyP500k14h14 14 14 25786 41714 83428 :=
  ChainAt.cons partP500k14h14_82 (chainP500k14h14_83)

private theorem chainP500k14h14_32 : ChainAt false policyP500k14h14 14 14 53439 0 83428 :=
  ChainAt.split (mid:=41714) (ChainAt.cons partP500k14h14_33 (ChainAt.cons partP500k14h14_34 (ChainAt.cons partP500k14h14_35 (chainP500k14h14_36)))) (ChainAt.cons partP500k14h14_74 (ChainAt.cons partP500k14h14_75 (ChainAt.cons partP500k14h14_76 (ChainAt.cons partP500k14h14_77 (ChainAt.cons partP500k14h14_78 (ChainAt.cons partP500k14h14_79 (ChainAt.cons partP500k14h14_80 (ChainAt.cons partP500k14h14_81 (chainP500k14h14_82)))))))))

private theorem chainP500k14h14_27 : ChainAt false policyP500k14h14 14 14 77726 0 83428 :=
  ChainAt.cons partP500k14h14_27 (ChainAt.cons partP500k14h14_28 (ChainAt.cons partP500k14h14_29 (ChainAt.cons partP500k14h14_30 (ChainAt.cons partP500k14h14_31 (chainP500k14h14_32)))))

private theorem partP500k14h14_84 : entry false policyP500k14h14 14 14 131508 110145 3 1382041 83428 166857 = true := by
  decide +kernel

private theorem partP500k14h14_85 : entry false policyP500k14h14 14 14 110145 91092 4 1231451 83428 166857 = true := by
  decide +kernel

private theorem partP500k14h14_86 : entry false policyP500k14h14 14 14 91092 75496 4 1076231 83428 166857 = true := by
  decide +kernel

private theorem partP500k14h14_87 : entry false policyP500k14h14 14 14 75496 63532 4 925749 83428 166857 = true := by
  decide +kernel

private theorem partP500k14h14_88 : entry false policyP500k14h14 14 14 63532 51774 4 785803 83428 166857 = true := by
  decide +kernel

private theorem partP500k14h14_89 : entry false policyP500k14h14 14 14 51774 40755 4 606371 83428 166857 = true := by
  decide +kernel

private theorem partP500k14h14_90 : entry false policyP500k14h14 14 14 40755 26329 5 283647 83428 166857 = true := by
  decide +kernel

private theorem chainP500k14h14_91 : ChainAt false policyP500k14h14 14 14 26329 83428 166857 :=
  ChainAt.close (by decide +kernel : min 166857 (Maple.exteriorCost 26329) < 83428)

private theorem chainP500k14h14_88 : ChainAt false policyP500k14h14 14 14 63532 83428 166857 :=
  ChainAt.cons partP500k14h14_88 (ChainAt.cons partP500k14h14_89 (ChainAt.cons partP500k14h14_90 (chainP500k14h14_91)))

private theorem chainP500k14h14_22 : ChainAt false policyP500k14h14 14 14 131508 0 166857 :=
  ChainAt.split (mid:=83428) (ChainAt.cons partP500k14h14_23 (ChainAt.cons partP500k14h14_24 (ChainAt.cons partP500k14h14_25 (ChainAt.cons partP500k14h14_26 (chainP500k14h14_27))))) (ChainAt.cons partP500k14h14_84 (ChainAt.cons partP500k14h14_85 (ChainAt.cons partP500k14h14_86 (ChainAt.cons partP500k14h14_87 (chainP500k14h14_88)))))

private theorem chainP500k14h14_13 : ChainAt false policyP500k14h14 14 14 189087 0 166857 :=
  ChainAt.cons partP500k14h14_13 (ChainAt.cons partP500k14h14_14 (ChainAt.cons partP500k14h14_15 (ChainAt.cons partP500k14h14_16 (ChainAt.cons partP500k14h14_17 (ChainAt.cons partP500k14h14_18 (ChainAt.cons partP500k14h14_19 (ChainAt.cons partP500k14h14_20 (ChainAt.cons partP500k14h14_21 (chainP500k14h14_22)))))))))

private theorem partP500k14h14_92 : entry false policyP500k14h14 14 14 189087 168918 3 1681065 166857 333714 = true := by
  decide +kernel

private theorem partP500k14h14_93 : entry false policyP500k14h14 14 14 168918 150862 3 1554939 166857 333714 = true := by
  decide +kernel

private theorem partP500k14h14_94 : entry false policyP500k14h14 14 14 150862 129230 3 1429725 166857 333714 = true := by
  decide +kernel

private theorem partP500k14h14_95 : entry false policyP500k14h14 14 14 129230 109937 3 1257513 166857 333714 = true := by
  decide +kernel

private theorem partP500k14h14_96 : entry false policyP500k14h14 14 14 109937 87626 4 1070495 166857 333714 = true := by
  decide +kernel

private theorem partP500k14h14_97 : entry false policyP500k14h14 14 14 87626 61568 4 761239 166857 333714 = true := by
  decide +kernel

private theorem chainP500k14h14_98 : ChainAt false policyP500k14h14 14 14 61568 166857 333714 :=
  ChainAt.close (by decide +kernel : min 333714 (Maple.exteriorCost 61568) < 166857)

private theorem chainP500k14h14_92 : ChainAt false policyP500k14h14 14 14 189087 166857 333714 :=
  ChainAt.cons partP500k14h14_92 (ChainAt.cons partP500k14h14_93 (ChainAt.cons partP500k14h14_94 (ChainAt.cons partP500k14h14_95 (ChainAt.cons partP500k14h14_96 (ChainAt.cons partP500k14h14_97 (chainP500k14h14_98))))))

private theorem chainP500k14h14_12 : ChainAt false policyP500k14h14 14 14 189087 0 333714 :=
  ChainAt.split (mid:=166857) (chainP500k14h14_13) (chainP500k14h14_92)

private theorem partP500k14h14_99 : entry false policyP500k14h14 14 14 222349 187538 3 1827131 333714 1000000 = true := by
  decide +kernel

private theorem partP500k14h14_100 : entry false policyP500k14h14 14 14 187538 153836 3 1553541 333714 1000000 = true := by
  decide +kernel

private theorem partP500k14h14_101 : entry false policyP500k14h14 14 14 153836 113306 3 1159383 333714 1000000 = true := by
  decide +kernel

private theorem chainP500k14h14_102 : ChainAt false policyP500k14h14 14 14 113306 333714 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 113306) < 333714)

private theorem chainP500k14h14_7 : ChainAt false policyP500k14h14 14 14 222349 0 1000000 :=
  ChainAt.split (mid:=333714) (ChainAt.cons partP500k14h14_8 (ChainAt.cons partP500k14h14_9 (ChainAt.cons partP500k14h14_10 (ChainAt.cons partP500k14h14_11 (chainP500k14h14_12))))) (ChainAt.cons partP500k14h14_99 (ChainAt.cons partP500k14h14_100 (ChainAt.cons partP500k14h14_101 (chainP500k14h14_102))))

private theorem coverP500k14h14 : Covers false policyP500k14h14 14 14 :=
  ChainAt.cons partP500k14h14_0 (ChainAt.cons partP500k14h14_1 (ChainAt.cons partP500k14h14_2 (ChainAt.cons partP500k14h14_3 (ChainAt.cons partP500k14h14_4 (ChainAt.cons partP500k14h14_5 (ChainAt.cons partP500k14h14_6 (chainP500k14h14_7)))))))

theorem rangeP500k14h14 : Section false 500 518 14 14 :=
  section_of (N:=500) (M:=518) (k:=14) (H:=14) (p:=10365) (u:=96823) (P:=27626) coverP500k14h14 tollP500k14h14 gainP500k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondForceCheck
