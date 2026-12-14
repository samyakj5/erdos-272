module

public import Conjectures.Erdos272.RiseExtraChain

/-! Refined column bounds for boards 632 to 660, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS632k17h17 : Mid.Policy := ⟨632, 660, 7, 4, 10083, 100344, false⟩

private theorem gainextraS632k17h17 : WorstPoint.Gram.checkGain true 17 43070 632 29 = true := by
  decide +kernel

private theorem tollextraS632k17h17 : WorstPoint.hitToll policyextraS632k17h17 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraS632k17h17_0 : entry true policyextraS632k17h17 17 17 254000 153085 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_1 : entry true policyextraS632k17h17 17 17 153085 132844 4 1568245 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_2 : entry true policyextraS632k17h17 17 17 132844 122635 4 1461113 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_3 : entry true policyextraS632k17h17 17 17 122635 111658 4 1403973 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_4 : entry true policyextraS632k17h17 17 17 111658 103211 4 1339813 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_5 : entry true policyextraS632k17h17 17 17 103211 97634 4 1288261 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_6 : entry true policyextraS632k17h17 17 17 97634 94147 4 1253059 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_7 : entry true policyextraS632k17h17 17 17 94147 91813 4 1230537 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_8 : entry true policyextraS632k17h17 17 17 91813 90418 4 1215229 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_9 : entry true policyextraS632k17h17 17 17 90418 89601 4 1205985 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_10 : entry true policyextraS632k17h17 17 17 89601 89045 5 1200539 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_11 : entry true policyextraS632k17h17 17 17 89045 88623 5 1196819 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_12 : entry true policyextraS632k17h17 17 17 88623 88324 5 1193987 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_14 : entry true policyextraS632k17h17 17 17 88324 82498 5 1191977 0 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_15 : entry true policyextraS632k17h17 17 17 82498 78644 5 1152101 0 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_16 : entry true policyextraS632k17h17 17 17 78644 76315 5 1124943 0 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_17 : entry true policyextraS632k17h17 17 17 76315 74621 5 1108209 0 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_18 : entry true policyextraS632k17h17 17 17 74621 73579 5 1095875 0 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_19 : entry true policyextraS632k17h17 17 17 73579 72965 5 1088219 0 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_20 : entry true policyextraS632k17h17 17 17 72965 72550 5 1083683 0 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_21 : entry true policyextraS632k17h17 17 17 72550 72217 5 1080607 0 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_23 : entry true policyextraS632k17h17 17 17 72217 69047 5 1078131 0 48955 = true := by
  decide +kernel

private theorem partextraS632k17h17_24 : entry true policyextraS632k17h17 17 17 69047 66949 5 1054273 0 48955 = true := by
  decide +kernel

private theorem partextraS632k17h17_25 : entry true policyextraS632k17h17 17 17 66949 65639 5 1038183 0 48955 = true := by
  decide +kernel

private theorem partextraS632k17h17_26 : entry true policyextraS632k17h17 17 17 65639 64804 5 1028007 0 48955 = true := by
  decide +kernel

private theorem partextraS632k17h17_27 : entry true policyextraS632k17h17 17 17 64804 64294 5 1021467 0 48955 = true := by
  decide +kernel

private theorem partextraS632k17h17_28 : entry true policyextraS632k17h17 17 17 64294 63941 5 1017453 0 48955 = true := by
  decide +kernel

private theorem partextraS632k17h17_29 : entry true policyextraS632k17h17 17 17 63941 63677 5 1014665 0 48955 = true := by
  decide +kernel

private theorem partextraS632k17h17_31 : entry true policyextraS632k17h17 17 17 63677 61862 5 1012575 0 24477 = true := by
  decide +kernel

private theorem partextraS632k17h17_32 : entry true policyextraS632k17h17 17 17 61862 60680 4 998084 0 24477 = true := by
  decide +kernel

private theorem partextraS632k17h17_33 : entry true policyextraS632k17h17 17 17 60680 58624 4 988534 0 24477 = true := by
  decide +kernel

private theorem partextraS632k17h17_34 : entry true policyextraS632k17h17 17 17 58624 55177 4 971696 0 24477 = true := by
  decide +kernel

private theorem partextraS632k17h17_35 : entry true policyextraS632k17h17 17 17 55177 49241 4 942792 0 24477 = true := by
  decide +kernel

private theorem partextraS632k17h17_36 : entry true policyextraS632k17h17 17 17 49241 38910 4 890814 0 24477 = true := by
  decide +kernel

private theorem partextraS632k17h17_37 : entry true policyextraS632k17h17 17 17 38910 20372 4 792226 0 24477 = true := by
  decide +kernel

private theorem partextraS632k17h17_38 : entry true policyextraS632k17h17 17 17 20372 0 3 574124 0 24477 = true := by
  decide +kernel

private theorem partextraS632k17h17_39 : entry true policyextraS632k17h17 17 17 63677 61902 5 960679 24477 48955 = true := by
  decide +kernel

private theorem partextraS632k17h17_40 : entry true policyextraS632k17h17 17 17 61902 60687 5 944911 24477 48955 = true := by
  decide +kernel

private theorem partextraS632k17h17_41 : entry true policyextraS632k17h17 17 17 60687 59006 4 933956 24477 48955 = true := by
  decide +kernel

private theorem partextraS632k17h17_42 : entry true policyextraS632k17h17 17 17 59006 56197 4 918570 24477 48955 = true := by
  decide +kernel

private theorem partextraS632k17h17_43 : entry true policyextraS632k17h17 17 17 56197 51359 4 892234 24477 48955 = true := by
  decide +kernel

private theorem partextraS632k17h17_44 : entry true policyextraS632k17h17 17 17 51359 43013 4 844824 24477 48955 = true := by
  decide +kernel

private theorem partextraS632k17h17_45 : entry true policyextraS632k17h17 17 17 43013 28378 4 755568 24477 48955 = true := by
  decide +kernel

private theorem partextraS632k17h17_46 : entry true policyextraS632k17h17 17 17 28378 1418 4 562672 24477 48955 = true := by
  decide +kernel

private theorem chainextraS632k17h17_47 : ChainAt true policyextraS632k17h17 17 17 1418 24477 48955 :=
  ChainAt.close (by decide +kernel : min 48955 (Maple.exteriorCost 1418) < 24477)

private theorem chainextraS632k17h17_30 : ChainAt true policyextraS632k17h17 17 17 63677 0 48955 :=
  ChainAt.split (mid:=24477) (ChainAt.cons partextraS632k17h17_31 (ChainAt.cons partextraS632k17h17_32 (ChainAt.cons partextraS632k17h17_33 (ChainAt.cons partextraS632k17h17_34 (ChainAt.cons partextraS632k17h17_35 (ChainAt.cons partextraS632k17h17_36 (ChainAt.cons partextraS632k17h17_37 (ChainAt.endAt partextraS632k17h17_38)))))))) (ChainAt.cons partextraS632k17h17_39 (ChainAt.cons partextraS632k17h17_40 (ChainAt.cons partextraS632k17h17_41 (ChainAt.cons partextraS632k17h17_42 (ChainAt.cons partextraS632k17h17_43 (ChainAt.cons partextraS632k17h17_44 (ChainAt.cons partextraS632k17h17_45 (ChainAt.cons partextraS632k17h17_46 (chainextraS632k17h17_47)))))))))

private theorem chainextraS632k17h17_27 : ChainAt true policyextraS632k17h17 17 17 64804 0 48955 :=
  ChainAt.cons partextraS632k17h17_27 (ChainAt.cons partextraS632k17h17_28 (ChainAt.cons partextraS632k17h17_29 (chainextraS632k17h17_30)))

private theorem partextraS632k17h17_48 : entry true policyextraS632k17h17 17 17 72217 69131 5 980555 48955 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_49 : entry true policyextraS632k17h17 17 17 69131 66894 5 952019 48955 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_50 : entry true policyextraS632k17h17 17 17 66894 65332 5 930721 48955 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_51 : entry true policyextraS632k17h17 17 17 65332 64290 5 915519 48955 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_52 : entry true policyextraS632k17h17 17 17 64290 63566 5 905217 48955 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_53 : entry true policyextraS632k17h17 17 17 63566 62990 5 897983 48955 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_54 : entry true policyextraS632k17h17 17 17 62990 62540 5 892179 48955 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_55 : entry true policyextraS632k17h17 17 17 62540 62241 5 887615 48955 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_56 : entry true policyextraS632k17h17 17 17 62241 62006 5 884567 48955 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_58 : entry true policyextraS632k17h17 17 17 62006 60304 5 882165 48955 73433 = true := by
  decide +kernel

private theorem partextraS632k17h17_59 : entry true policyextraS632k17h17 17 17 60304 58447 4 864532 48955 73433 = true := by
  decide +kernel

private theorem partextraS632k17h17_60 : entry true policyextraS632k17h17 17 17 58447 55312 4 844816 48955 73433 = true := by
  decide +kernel

private theorem partextraS632k17h17_61 : entry true policyextraS632k17h17 17 17 55312 49897 4 810292 48955 73433 = true := by
  decide +kernel

private theorem partextraS632k17h17_62 : entry true policyextraS632k17h17 17 17 49897 40451 4 746322 48955 73433 = true := by
  decide +kernel

private theorem partextraS632k17h17_63 : entry true policyextraS632k17h17 17 17 40451 23592 4 616050 48955 73433 = true := by
  decide +kernel

private theorem chainextraS632k17h17_64 : ChainAt true policyextraS632k17h17 17 17 23592 48955 73433 :=
  ChainAt.close (by decide +kernel : min 73433 (Maple.exteriorCost 23592) < 48955)

private theorem partextraS632k17h17_65 : entry true policyextraS632k17h17 17 17 62006 59124 5 802909 73433 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_66 : entry true policyextraS632k17h17 17 17 59124 56030 4 766582 73433 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_67 : entry true policyextraS632k17h17 17 17 56030 50603 4 725032 73433 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_68 : entry true policyextraS632k17h17 17 17 50603 40904 4 643782 73433 97911 = true := by
  decide +kernel

private theorem partextraS632k17h17_69 : entry true policyextraS632k17h17 17 17 40904 21609 4 447674 73433 97911 = true := by
  decide +kernel

private theorem chainextraS632k17h17_70 : ChainAt true policyextraS632k17h17 17 17 21609 73433 97911 :=
  ChainAt.close (by decide +kernel : min 97911 (Maple.exteriorCost 21609) < 73433)

private theorem chainextraS632k17h17_57 : ChainAt true policyextraS632k17h17 17 17 62006 48955 97911 :=
  ChainAt.split (mid:=73433) (ChainAt.cons partextraS632k17h17_58 (ChainAt.cons partextraS632k17h17_59 (ChainAt.cons partextraS632k17h17_60 (ChainAt.cons partextraS632k17h17_61 (ChainAt.cons partextraS632k17h17_62 (ChainAt.cons partextraS632k17h17_63 (chainextraS632k17h17_64))))))) (ChainAt.cons partextraS632k17h17_65 (ChainAt.cons partextraS632k17h17_66 (ChainAt.cons partextraS632k17h17_67 (ChainAt.cons partextraS632k17h17_68 (ChainAt.cons partextraS632k17h17_69 (chainextraS632k17h17_70))))))

private theorem chainextraS632k17h17_52 : ChainAt true policyextraS632k17h17 17 17 64290 48955 97911 :=
  ChainAt.cons partextraS632k17h17_52 (ChainAt.cons partextraS632k17h17_53 (ChainAt.cons partextraS632k17h17_54 (ChainAt.cons partextraS632k17h17_55 (ChainAt.cons partextraS632k17h17_56 (chainextraS632k17h17_57)))))

private theorem chainextraS632k17h17_22 : ChainAt true policyextraS632k17h17 17 17 72217 0 97911 :=
  ChainAt.split (mid:=48955) (ChainAt.cons partextraS632k17h17_23 (ChainAt.cons partextraS632k17h17_24 (ChainAt.cons partextraS632k17h17_25 (ChainAt.cons partextraS632k17h17_26 (chainextraS632k17h17_27))))) (ChainAt.cons partextraS632k17h17_48 (ChainAt.cons partextraS632k17h17_49 (ChainAt.cons partextraS632k17h17_50 (ChainAt.cons partextraS632k17h17_51 (chainextraS632k17h17_52)))))

private theorem partextraS632k17h17_71 : entry true policyextraS632k17h17 17 17 88324 82576 5 1016485 97911 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_72 : entry true policyextraS632k17h17 17 17 82576 77350 5 958151 97911 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_73 : entry true policyextraS632k17h17 17 17 77350 72687 5 900921 97911 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_74 : entry true policyextraS632k17h17 17 17 72687 68141 5 845593 97911 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_75 : entry true policyextraS632k17h17 17 17 68141 63692 5 786659 97911 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_76 : entry true policyextraS632k17h17 17 17 63692 59204 5 722599 97911 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_77 : entry true policyextraS632k17h17 17 17 59204 54291 5 648827 97911 1000000 = true := by
  decide +kernel

private theorem partextraS632k17h17_78 : entry true policyextraS632k17h17 17 17 54291 45144 5 550754 97911 1000000 = true := by
  decide +kernel

private theorem chainextraS632k17h17_79 : ChainAt true policyextraS632k17h17 17 17 45144 97911 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 45144) < 97911)

private theorem chainextraS632k17h17_13 : ChainAt true policyextraS632k17h17 17 17 88324 0 1000000 :=
  ChainAt.split (mid:=97911) (ChainAt.cons partextraS632k17h17_14 (ChainAt.cons partextraS632k17h17_15 (ChainAt.cons partextraS632k17h17_16 (ChainAt.cons partextraS632k17h17_17 (ChainAt.cons partextraS632k17h17_18 (ChainAt.cons partextraS632k17h17_19 (ChainAt.cons partextraS632k17h17_20 (ChainAt.cons partextraS632k17h17_21 (chainextraS632k17h17_22))))))))) (ChainAt.cons partextraS632k17h17_71 (ChainAt.cons partextraS632k17h17_72 (ChainAt.cons partextraS632k17h17_73 (ChainAt.cons partextraS632k17h17_74 (ChainAt.cons partextraS632k17h17_75 (ChainAt.cons partextraS632k17h17_76 (ChainAt.cons partextraS632k17h17_77 (ChainAt.cons partextraS632k17h17_78 (chainextraS632k17h17_79)))))))))

private theorem coverextraS632k17h17 : Covers true policyextraS632k17h17 17 17 :=
  ChainAt.cons partextraS632k17h17_0 (ChainAt.cons partextraS632k17h17_1 (ChainAt.cons partextraS632k17h17_2 (ChainAt.cons partextraS632k17h17_3 (ChainAt.cons partextraS632k17h17_4 (ChainAt.cons partextraS632k17h17_5 (ChainAt.cons partextraS632k17h17_6 (ChainAt.cons partextraS632k17h17_7 (ChainAt.cons partextraS632k17h17_8 (ChainAt.cons partextraS632k17h17_9 (ChainAt.cons partextraS632k17h17_10 (ChainAt.cons partextraS632k17h17_11 (ChainAt.cons partextraS632k17h17_12 (chainextraS632k17h17_13)))))))))))))

theorem rangeextraS632k17h17 : Section true 632 660 17 17 :=
  section_of (p:=10083) (u:=100344) (P:=43070) coverextraS632k17h17 tollextraS632k17h17 gainextraS632k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraCheck
