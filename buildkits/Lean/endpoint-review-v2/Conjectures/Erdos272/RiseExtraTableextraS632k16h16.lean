module

public import Conjectures.Erdos272.RiseExtraChain

/-! Refined column bounds for boards 632 to 660, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS632k16h16 : Mid.Policy := ⟨632, 660, 7, 4, 9855, 99280, false⟩

private theorem gainextraS632k16h16 : WorstPoint.Gram.checkGain true 16 40260 632 29 = true := by
  decide +kernel

private theorem tollextraS632k16h16 : WorstPoint.hitToll policyextraS632k16h16 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraS632k16h16_0 : entry true policyextraS632k16h16 16 16 254000 148363 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_1 : entry true policyextraS632k16h16 16 16 148363 125469 4 1543919 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_2 : entry true policyextraS632k16h16 16 16 125469 112984 4 1420067 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_3 : entry true policyextraS632k16h16 16 16 112984 98072 4 1347725 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_4 : entry true policyextraS632k16h16 16 16 98072 87565 4 1255859 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_5 : entry true policyextraS632k16h16 16 16 87565 80420 4 1186857 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_6 : entry true policyextraS632k16h16 16 16 80420 75617 4 1137539 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_7 : entry true policyextraS632k16h16 16 16 75617 72192 4 1103143 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_8 : entry true policyextraS632k16h16 16 16 72192 69888 4 1077945 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_9 : entry true policyextraS632k16h16 16 16 69888 68399 4 1060655 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_10 : entry true policyextraS632k16h16 16 16 68399 67451 4 1049331 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_11 : entry true policyextraS632k16h16 16 16 67451 66851 4 1042055 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_12 : entry true policyextraS632k16h16 16 16 66851 66406 4 1037425 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_13 : entry true policyextraS632k16h16 16 16 66406 66100 4 1033977 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_15 : entry true policyextraS632k16h16 16 16 66100 61931 4 1031599 0 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_16 : entry true policyextraS632k16h16 16 16 61931 59635 4 998639 0 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_17 : entry true policyextraS632k16h16 16 16 59635 58457 4 980013 0 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_18 : entry true policyextraS632k16h16 16 16 58457 57886 4 970317 0 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_19 : entry true policyextraS632k16h16 16 16 57886 57556 4 965583 0 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_21 : entry true policyextraS632k16h16 16 16 57556 55287 4 962835 0 35582 = true := by
  decide +kernel

private theorem partextraS632k16h16_22 : entry true policyextraS632k16h16 16 16 55287 53968 4 943729 0 35582 = true := by
  decide +kernel

private theorem partextraS632k16h16_23 : entry true policyextraS632k16h16 16 16 53968 53216 4 932443 0 35582 = true := by
  decide +kernel

private theorem partextraS632k16h16_24 : entry true policyextraS632k16h16 16 16 53216 52836 4 925945 0 35582 = true := by
  decide +kernel

private theorem partextraS632k16h16_26 : entry true policyextraS632k16h16 16 16 52836 51460 4 922645 0 17791 = true := by
  decide +kernel

private theorem partextraS632k16h16_27 : entry true policyextraS632k16h16 16 16 51460 50468 5 910593 0 17791 = true := by
  decide +kernel

private theorem partextraS632k16h16_28 : entry true policyextraS632k16h16 16 16 50468 49765 5 901805 0 17791 = true := by
  decide +kernel

private theorem partextraS632k16h16_29 : entry true policyextraS632k16h16 16 16 49765 49200 5 895525 0 17791 = true := by
  decide +kernel

private theorem partextraS632k16h16_30 : entry true policyextraS632k16h16 16 16 49200 48744 5 890445 0 17791 = true := by
  decide +kernel

private theorem partextraS632k16h16_31 : entry true policyextraS632k16h16 16 16 48744 48390 5 886323 0 17791 = true := by
  decide +kernel

private theorem partextraS632k16h16_32 : entry true policyextraS632k16h16 16 16 48390 48113 5 883111 0 17791 = true := by
  decide +kernel

private theorem partextraS632k16h16_34 : entry true policyextraS632k16h16 16 16 48113 47282 5 880589 0 8895 = true := by
  decide +kernel

private theorem partextraS632k16h16_35 : entry true policyextraS632k16h16 16 16 47282 46127 4 872978 0 8895 = true := by
  decide +kernel

private theorem partextraS632k16h16_36 : entry true policyextraS632k16h16 16 16 46127 43905 4 862288 0 8895 = true := by
  decide +kernel

private theorem partextraS632k16h16_37 : entry true policyextraS632k16h16 16 16 43905 39601 4 841342 0 8895 = true := by
  decide +kernel

private theorem partextraS632k16h16_38 : entry true policyextraS632k16h16 16 16 39601 31067 4 799202 0 8895 = true := by
  decide +kernel

private theorem partextraS632k16h16_39 : entry true policyextraS632k16h16 16 16 31067 13733 4 708234 0 8895 = true := by
  decide +kernel

private theorem partextraS632k16h16_40 : entry true policyextraS632k16h16 16 16 13733 0 2 471952 0 8895 = true := by
  decide +kernel

private theorem partextraS632k16h16_41 : entry true policyextraS632k16h16 16 16 48113 47097 5 857033 8895 17791 = true := by
  decide +kernel

private theorem partextraS632k16h16_42 : entry true policyextraS632k16h16 16 16 47097 45386 4 847252 8895 17791 = true := by
  decide +kernel

private theorem partextraS632k16h16_43 : entry true policyextraS632k16h16 16 16 45386 42064 4 830518 8895 17791 = true := by
  decide +kernel

private theorem partextraS632k16h16_44 : entry true policyextraS632k16h16 16 16 42064 35558 4 796994 8895 17791 = true := by
  decide +kernel

private theorem partextraS632k16h16_45 : entry true policyextraS632k16h16 16 16 35558 22534 4 726742 8895 17791 = true := by
  decide +kernel

private theorem partextraS632k16h16_46 : entry true policyextraS632k16h16 16 16 22534 0 3 559230 8895 17791 = true := by
  decide +kernel

private theorem chainextraS632k16h16_33 : ChainAt true policyextraS632k16h16 16 16 48113 0 17791 :=
  ChainAt.split (mid:=8895) (ChainAt.cons partextraS632k16h16_34 (ChainAt.cons partextraS632k16h16_35 (ChainAt.cons partextraS632k16h16_36 (ChainAt.cons partextraS632k16h16_37 (ChainAt.cons partextraS632k16h16_38 (ChainAt.cons partextraS632k16h16_39 (ChainAt.endAt partextraS632k16h16_40))))))) (ChainAt.cons partextraS632k16h16_41 (ChainAt.cons partextraS632k16h16_42 (ChainAt.cons partextraS632k16h16_43 (ChainAt.cons partextraS632k16h16_44 (ChainAt.cons partextraS632k16h16_45 (ChainAt.endAt partextraS632k16h16_46))))))

private theorem chainextraS632k16h16_27 : ChainAt true policyextraS632k16h16 16 16 51460 0 17791 :=
  ChainAt.cons partextraS632k16h16_27 (ChainAt.cons partextraS632k16h16_28 (ChainAt.cons partextraS632k16h16_29 (ChainAt.cons partextraS632k16h16_30 (ChainAt.cons partextraS632k16h16_31 (ChainAt.cons partextraS632k16h16_32 (chainextraS632k16h16_33))))))

private theorem partextraS632k16h16_47 : entry true policyextraS632k16h16 16 16 52836 51347 5 878019 17791 35582 = true := by
  decide +kernel

private theorem partextraS632k16h16_48 : entry true policyextraS632k16h16 16 16 51347 50120 5 863703 17791 35582 = true := by
  decide +kernel

private theorem partextraS632k16h16_49 : entry true policyextraS632k16h16 16 16 50120 49145 5 851715 17791 35582 = true := by
  decide +kernel

private theorem partextraS632k16h16_50 : entry true policyextraS632k16h16 16 16 49145 48375 5 842063 17791 35582 = true := by
  decide +kernel

private theorem partextraS632k16h16_51 : entry true policyextraS632k16h16 16 16 48375 47753 5 834359 17791 35582 = true := by
  decide +kernel

private theorem partextraS632k16h16_52 : entry true policyextraS632k16h16 16 16 47753 46780 4 828078 17791 35582 = true := by
  decide +kernel

private theorem partextraS632k16h16_53 : entry true policyextraS632k16h16 16 16 46780 44874 4 818154 17791 35582 = true := by
  decide +kernel

private theorem partextraS632k16h16_54 : entry true policyextraS632k16h16 16 16 44874 41145 4 798336 17791 35582 = true := by
  decide +kernel

private theorem partextraS632k16h16_55 : entry true policyextraS632k16h16 16 16 41145 33807 4 757990 17791 35582 = true := by
  decide +kernel

private theorem partextraS632k16h16_56 : entry true policyextraS632k16h16 16 16 33807 18893 4 671120 17791 35582 = true := by
  decide +kernel

private theorem partextraS632k16h16_57 : entry true policyextraS632k16h16 16 16 18893 0 3 440312 17791 35582 = true := by
  decide +kernel

private theorem chainextraS632k16h16_48 : ChainAt true policyextraS632k16h16 16 16 51347 17791 35582 :=
  ChainAt.cons partextraS632k16h16_48 (ChainAt.cons partextraS632k16h16_49 (ChainAt.cons partextraS632k16h16_50 (ChainAt.cons partextraS632k16h16_51 (ChainAt.cons partextraS632k16h16_52 (ChainAt.cons partextraS632k16h16_53 (ChainAt.cons partextraS632k16h16_54 (ChainAt.cons partextraS632k16h16_55 (ChainAt.cons partextraS632k16h16_56 (ChainAt.endAt partextraS632k16h16_57)))))))))

private theorem chainextraS632k16h16_25 : ChainAt true policyextraS632k16h16 16 16 52836 0 35582 :=
  ChainAt.split (mid:=17791) (ChainAt.cons partextraS632k16h16_26 (chainextraS632k16h16_27)) (ChainAt.cons partextraS632k16h16_47 (chainextraS632k16h16_48))

private theorem partextraS632k16h16_58 : entry true policyextraS632k16h16 16 16 57556 55427 4 875181 35582 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_59 : entry true policyextraS632k16h16 16 16 55427 54100 4 853623 35582 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_60 : entry true policyextraS632k16h16 16 16 54100 53061 5 839877 35582 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_61 : entry true policyextraS632k16h16 16 16 53061 52245 5 828941 35582 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_62 : entry true policyextraS632k16h16 16 16 52245 51586 5 820241 35582 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_63 : entry true policyextraS632k16h16 16 16 51586 51050 5 813139 35582 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_64 : entry true policyextraS632k16h16 16 16 51050 50464 5 807311 35582 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_65 : entry true policyextraS632k16h16 16 16 50464 49999 5 800887 35582 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_66 : entry true policyextraS632k16h16 16 16 49999 49571 5 795749 35582 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_67 : entry true policyextraS632k16h16 16 16 49571 49261 5 790987 35582 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_68 : entry true policyextraS632k16h16 16 16 49261 49000 5 787517 35582 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_70 : entry true policyextraS632k16h16 16 16 49000 47468 5 784583 35582 53373 = true := by
  decide +kernel

private theorem partextraS632k16h16_71 : entry true policyextraS632k16h16 16 16 47468 45149 4 767110 35582 53373 = true := by
  decide +kernel

private theorem partextraS632k16h16_72 : entry true policyextraS632k16h16 16 16 45149 40569 4 739792 35582 53373 = true := by
  decide +kernel

private theorem partextraS632k16h16_73 : entry true policyextraS632k16h16 16 16 40569 31413 4 682240 35582 53373 = true := by
  decide +kernel

private theorem partextraS632k16h16_74 : entry true policyextraS632k16h16 16 16 31413 12370 4 546612 35582 53373 = true := by
  decide +kernel

private theorem chainextraS632k16h16_75 : ChainAt true policyextraS632k16h16 16 16 12370 35582 53373 :=
  ChainAt.close (by decide +kernel : min 53373 (Maple.exteriorCost 12370) < 35582)

private theorem partextraS632k16h16_76 : entry true policyextraS632k16h16 16 16 49000 46100 5 716917 53373 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_77 : entry true policyextraS632k16h16 16 16 46100 40979 4 677406 53373 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_78 : entry true policyextraS632k16h16 16 16 40979 30562 4 599922 53373 71165 = true := by
  decide +kernel

private theorem partextraS632k16h16_79 : entry true policyextraS632k16h16 16 16 30562 7251 4 380876 53373 71165 = true := by
  decide +kernel

private theorem chainextraS632k16h16_80 : ChainAt true policyextraS632k16h16 16 16 7251 53373 71165 :=
  ChainAt.close (by decide +kernel : min 71165 (Maple.exteriorCost 7251) < 53373)

private theorem chainextraS632k16h16_69 : ChainAt true policyextraS632k16h16 16 16 49000 35582 71165 :=
  ChainAt.split (mid:=53373) (ChainAt.cons partextraS632k16h16_70 (ChainAt.cons partextraS632k16h16_71 (ChainAt.cons partextraS632k16h16_72 (ChainAt.cons partextraS632k16h16_73 (ChainAt.cons partextraS632k16h16_74 (chainextraS632k16h16_75)))))) (ChainAt.cons partextraS632k16h16_76 (ChainAt.cons partextraS632k16h16_77 (ChainAt.cons partextraS632k16h16_78 (ChainAt.cons partextraS632k16h16_79 (chainextraS632k16h16_80)))))

private theorem chainextraS632k16h16_64 : ChainAt true policyextraS632k16h16 16 16 51050 35582 71165 :=
  ChainAt.cons partextraS632k16h16_64 (ChainAt.cons partextraS632k16h16_65 (ChainAt.cons partextraS632k16h16_66 (ChainAt.cons partextraS632k16h16_67 (ChainAt.cons partextraS632k16h16_68 (chainextraS632k16h16_69)))))

private theorem chainextraS632k16h16_20 : ChainAt true policyextraS632k16h16 16 16 57556 0 71165 :=
  ChainAt.split (mid:=35582) (ChainAt.cons partextraS632k16h16_21 (ChainAt.cons partextraS632k16h16_22 (ChainAt.cons partextraS632k16h16_23 (ChainAt.cons partextraS632k16h16_24 (chainextraS632k16h16_25))))) (ChainAt.cons partextraS632k16h16_58 (ChainAt.cons partextraS632k16h16_59 (ChainAt.cons partextraS632k16h16_60 (ChainAt.cons partextraS632k16h16_61 (ChainAt.cons partextraS632k16h16_62 (ChainAt.cons partextraS632k16h16_63 (chainextraS632k16h16_64)))))))

private theorem partextraS632k16h16_81 : entry true policyextraS632k16h16 16 16 66100 61854 4 858651 71165 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_82 : entry true policyextraS632k16h16 16 16 61854 58607 4 809311 71165 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_83 : entry true policyextraS632k16h16 16 16 58607 55747 5 768949 71165 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_84 : entry true policyextraS632k16h16 16 16 55747 52615 5 731099 71165 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_85 : entry true policyextraS632k16h16 16 16 52615 49126 5 686621 71165 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_86 : entry true policyextraS632k16h16 16 16 49126 44944 5 632311 71165 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_87 : entry true policyextraS632k16h16 16 16 44944 36766 4 557892 71165 1000000 = true := by
  decide +kernel

private theorem partextraS632k16h16_88 : entry true policyextraS632k16h16 16 16 36766 17250 4 343506 71165 1000000 = true := by
  decide +kernel

private theorem chainextraS632k16h16_89 : ChainAt true policyextraS632k16h16 16 16 17250 71165 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 17250) < 71165)

private theorem chainextraS632k16h16_14 : ChainAt true policyextraS632k16h16 16 16 66100 0 1000000 :=
  ChainAt.split (mid:=71165) (ChainAt.cons partextraS632k16h16_15 (ChainAt.cons partextraS632k16h16_16 (ChainAt.cons partextraS632k16h16_17 (ChainAt.cons partextraS632k16h16_18 (ChainAt.cons partextraS632k16h16_19 (chainextraS632k16h16_20)))))) (ChainAt.cons partextraS632k16h16_81 (ChainAt.cons partextraS632k16h16_82 (ChainAt.cons partextraS632k16h16_83 (ChainAt.cons partextraS632k16h16_84 (ChainAt.cons partextraS632k16h16_85 (ChainAt.cons partextraS632k16h16_86 (ChainAt.cons partextraS632k16h16_87 (ChainAt.cons partextraS632k16h16_88 (chainextraS632k16h16_89)))))))))

private theorem chainextraS632k16h16_13 : ChainAt true policyextraS632k16h16 16 16 66406 0 1000000 :=
  ChainAt.cons partextraS632k16h16_13 (chainextraS632k16h16_14)

private theorem coverextraS632k16h16 : Covers true policyextraS632k16h16 16 16 :=
  ChainAt.cons partextraS632k16h16_0 (ChainAt.cons partextraS632k16h16_1 (ChainAt.cons partextraS632k16h16_2 (ChainAt.cons partextraS632k16h16_3 (ChainAt.cons partextraS632k16h16_4 (ChainAt.cons partextraS632k16h16_5 (ChainAt.cons partextraS632k16h16_6 (ChainAt.cons partextraS632k16h16_7 (ChainAt.cons partextraS632k16h16_8 (ChainAt.cons partextraS632k16h16_9 (ChainAt.cons partextraS632k16h16_10 (ChainAt.cons partextraS632k16h16_11 (ChainAt.cons partextraS632k16h16_12 (chainextraS632k16h16_13)))))))))))))

theorem rangeextraS632k16h16 : Section true 632 660 16 16 :=
  section_of (p:=9855) (u:=99280) (P:=40260) coverextraS632k16h16 tollextraS632k16h16 gainextraS632k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraCheck
