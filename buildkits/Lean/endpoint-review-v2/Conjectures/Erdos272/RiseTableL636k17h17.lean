module

public import Conjectures.Erdos272.RiseLiteChain

/-! Refined column bounds for boards 636 to 639, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL636k17h17 : Mid.Policy := ⟨636, 639, 8, 5, 9659, 101333, false⟩

private theorem gainL636k17h17 : WorstPoint.Gram.checkGain true 16 40642 636 4 = true := by
  decide +kernel

private theorem tollL636k17h17 : WorstPoint.hitToll policyL636k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL636k17h17_0 : entry false policyL636k17h17 17 17 254000 147220 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_1 : entry false policyL636k17h17 17 17 147220 125566 4 1537973 0 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_2 : entry false policyL636k17h17 17 17 125566 113865 4 1420613 0 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_3 : entry false policyL636k17h17 17 17 113865 99796 4 1352957 0 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_4 : entry false policyL636k17h17 17 17 99796 90326 4 1266823 0 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_5 : entry false policyL636k17h17 17 17 90326 84171 4 1205373 0 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_6 : entry false policyL636k17h17 17 17 84171 80028 4 1163691 0 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_7 : entry false policyL636k17h17 17 17 80028 77455 4 1134771 0 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_8 : entry false policyL636k17h17 17 17 77455 75542 4 1116431 0 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_9 : entry false policyL636k17h17 17 17 75542 74342 4 1102599 0 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_10 : entry false policyL636k17h17 17 17 74342 73524 4 1093831 0 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_11 : entry false policyL636k17h17 17 17 73524 73027 4 1087815 0 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_12 : entry false policyL636k17h17 17 17 73027 72728 4 1084143 0 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_14 : entry false policyL636k17h17 17 17 72728 68311 4 1081927 0 78963 = true := by
  decide +kernel

private theorem partL636k17h17_15 : entry false policyL636k17h17 17 17 68311 65932 4 1048657 0 78963 = true := by
  decide +kernel

private theorem partL636k17h17_16 : entry false policyL636k17h17 17 17 65932 64763 4 1030291 0 78963 = true := by
  decide +kernel

private theorem partL636k17h17_17 : entry false policyL636k17h17 17 17 64763 64144 4 1021145 0 78963 = true := by
  decide +kernel

private theorem partL636k17h17_18 : entry false policyL636k17h17 17 17 64144 63835 4 1016269 0 78963 = true := by
  decide +kernel

private theorem partL636k17h17_19 : entry false policyL636k17h17 17 17 63835 63598 4 1013825 0 78963 = true := by
  decide +kernel

private theorem partL636k17h17_21 : entry false policyL636k17h17 17 17 63598 61306 4 1011947 0 39481 = true := by
  decide +kernel

private theorem partL636k17h17_22 : entry false policyL636k17h17 17 17 61306 60109 4 993603 0 39481 = true := by
  decide +kernel

private theorem partL636k17h17_23 : entry false policyL636k17h17 17 17 60109 59466 4 983887 0 39481 = true := by
  decide +kernel

private theorem partL636k17h17_24 : entry false policyL636k17h17 17 17 59466 59158 4 978629 0 39481 = true := by
  decide +kernel

private theorem partL636k17h17_25 : entry false policyL636k17h17 17 17 59158 58892 5 976099 0 39481 = true := by
  decide +kernel

private theorem partL636k17h17_27 : entry false policyL636k17h17 17 17 58892 57258 5 973909 0 19740 = true := by
  decide +kernel

private theorem partL636k17h17_28 : entry false policyL636k17h17 17 17 57258 56084 5 960347 0 19740 = true := by
  decide +kernel

private theorem partL636k17h17_29 : entry false policyL636k17h17 17 17 56084 55210 5 950485 0 19740 = true := by
  decide +kernel

private theorem partL636k17h17_30 : entry false policyL636k17h17 17 17 55210 54574 5 943075 0 19740 = true := by
  decide +kernel

private theorem partL636k17h17_31 : entry false policyL636k17h17 17 17 54574 54128 5 937645 0 19740 = true := by
  decide +kernel

private theorem partL636k17h17_32 : entry false policyL636k17h17 17 17 54128 53847 5 933819 0 19740 = true := by
  decide +kernel

private theorem partL636k17h17_33 : entry false policyL636k17h17 17 17 53847 53342 4 931400 0 19740 = true := by
  decide +kernel

private theorem partL636k17h17_34 : entry false policyL636k17h17 17 17 53342 52365 4 927036 0 19740 = true := by
  decide +kernel

private theorem partL636k17h17_35 : entry false policyL636k17h17 17 17 52365 50545 4 918538 0 19740 = true := by
  decide +kernel

private theorem partL636k17h17_36 : entry false policyL636k17h17 17 17 50545 47119 4 902490 0 19740 = true := by
  decide +kernel

private theorem partL636k17h17_37 : entry false policyL636k17h17 17 17 47119 40685 4 871478 0 19740 = true := by
  decide +kernel

private theorem partL636k17h17_38 : entry false policyL636k17h17 17 17 40685 28272 4 810022 0 19740 = true := by
  decide +kernel

private theorem partL636k17h17_39 : entry false policyL636k17h17 17 17 28272 3492 4 675772 0 19740 = true := by
  decide +kernel

private theorem partL636k17h17_40 : entry false policyL636k17h17 17 17 3492 0 2 239574 0 19740 = true := by
  decide +kernel

private theorem chainL636k17h17_27 : ChainAt false policyL636k17h17 17 17 58892 0 19740 :=
  ChainAt.cons partL636k17h17_27 (ChainAt.cons partL636k17h17_28 (ChainAt.cons partL636k17h17_29 (ChainAt.cons partL636k17h17_30 (ChainAt.cons partL636k17h17_31 (ChainAt.cons partL636k17h17_32 (ChainAt.cons partL636k17h17_33 (ChainAt.cons partL636k17h17_34 (ChainAt.cons partL636k17h17_35 (ChainAt.cons partL636k17h17_36 (ChainAt.cons partL636k17h17_37 (ChainAt.cons partL636k17h17_38 (ChainAt.cons partL636k17h17_39 (ChainAt.endAt partL636k17h17_40)))))))))))))

private theorem partL636k17h17_41 : entry false policyL636k17h17 17 17 58892 57144 5 929199 19740 39481 = true := by
  decide +kernel

private theorem partL636k17h17_42 : entry false policyL636k17h17 17 17 57144 55837 5 913281 19740 39481 = true := by
  decide +kernel

private theorem partL636k17h17_43 : entry false policyL636k17h17 17 17 55837 54851 5 901187 19740 39481 = true := by
  decide +kernel

private theorem partL636k17h17_44 : entry false policyL636k17h17 17 17 54851 54106 5 891949 19740 39481 = true := by
  decide +kernel

private theorem partL636k17h17_45 : entry false policyL636k17h17 17 17 54106 53173 4 884902 19740 39481 = true := by
  decide +kernel

private theorem partL636k17h17_46 : entry false policyL636k17h17 17 17 53173 51413 4 875992 19740 39481 = true := by
  decide +kernel

private theorem partL636k17h17_47 : entry false policyL636k17h17 17 17 51413 48046 4 858920 19740 39481 = true := by
  decide +kernel

private theorem partL636k17h17_48 : entry false policyL636k17h17 17 17 48046 41750 4 825224 19740 39481 = true := by
  decide +kernel

private theorem partL636k17h17_49 : entry false policyL636k17h17 17 17 41750 29646 4 757970 19740 39481 = true := by
  decide +kernel

private theorem partL636k17h17_50 : entry false policyL636k17h17 17 17 29646 5371 4 606574 19740 39481 = true := by
  decide +kernel

private theorem chainL636k17h17_51 : ChainAt false policyL636k17h17 17 17 5371 19740 39481 :=
  ChainAt.close (by decide +kernel : min 39481 (Maple.exteriorCost 5371) < 19740)

private theorem chainL636k17h17_41 : ChainAt false policyL636k17h17 17 17 58892 19740 39481 :=
  ChainAt.cons partL636k17h17_41 (ChainAt.cons partL636k17h17_42 (ChainAt.cons partL636k17h17_43 (ChainAt.cons partL636k17h17_44 (ChainAt.cons partL636k17h17_45 (ChainAt.cons partL636k17h17_46 (ChainAt.cons partL636k17h17_47 (ChainAt.cons partL636k17h17_48 (ChainAt.cons partL636k17h17_49 (ChainAt.cons partL636k17h17_50 (chainL636k17h17_51))))))))))

private theorem chainL636k17h17_26 : ChainAt false policyL636k17h17 17 17 58892 0 39481 :=
  ChainAt.split (mid:=19740) (chainL636k17h17_27) (chainL636k17h17_41)

private theorem partL636k17h17_52 : entry false policyL636k17h17 17 17 63598 61652 4 923565 39481 78963 = true := by
  decide +kernel

private theorem partL636k17h17_53 : entry false policyL636k17h17 17 17 61652 60328 5 904855 39481 78963 = true := by
  decide +kernel

private theorem partL636k17h17_54 : entry false policyL636k17h17 17 17 60328 59331 5 891877 39481 78963 = true := by
  decide +kernel

private theorem partL636k17h17_55 : entry false policyL636k17h17 17 17 59331 58424 5 881965 39481 78963 = true := by
  decide +kernel

private theorem partL636k17h17_56 : entry false policyL636k17h17 17 17 58424 57648 5 872841 39481 78963 = true := by
  decide +kernel

private theorem partL636k17h17_57 : entry false policyL636k17h17 17 17 57648 57043 5 864951 39481 78963 = true := by
  decide +kernel

private theorem partL636k17h17_58 : entry false policyL636k17h17 17 17 57043 56515 5 858743 39481 78963 = true := by
  decide +kernel

private theorem partL636k17h17_59 : entry false policyL636k17h17 17 17 56515 56114 5 853285 39481 78963 = true := by
  decide +kernel

private theorem partL636k17h17_60 : entry false policyL636k17h17 17 17 56114 55803 5 849113 39481 78963 = true := by
  decide +kernel

private theorem partL636k17h17_61 : entry false policyL636k17h17 17 17 55803 55564 5 845863 39481 78963 = true := by
  decide +kernel

private theorem partL636k17h17_63 : entry false policyL636k17h17 17 17 55564 54036 5 843355 39481 59222 = true := by
  decide +kernel

private theorem partL636k17h17_64 : entry false policyL636k17h17 17 17 54036 52105 4 827122 39481 59222 = true := by
  decide +kernel

private theorem partL636k17h17_65 : entry false policyL636k17h17 17 17 52105 48446 4 806088 39481 59222 = true := by
  decide +kernel

private theorem partL636k17h17_66 : entry false policyL636k17h17 17 17 48446 41497 4 764456 39481 59222 = true := by
  decide +kernel

private theorem partL636k17h17_67 : entry false policyL636k17h17 17 17 41497 27937 4 677426 39481 59222 = true := by
  decide +kernel

private theorem partL636k17h17_68 : entry false policyL636k17h17 17 17 27937 0 4 452810 39481 59222 = true := by
  decide +kernel

private theorem partL636k17h17_69 : entry false policyL636k17h17 17 17 55564 52810 5 776839 59222 78963 = true := by
  decide +kernel

private theorem partL636k17h17_70 : entry false policyL636k17h17 17 17 52810 48477 4 742300 59222 78963 = true := by
  decide +kernel

private theorem partL636k17h17_71 : entry false policyL636k17h17 17 17 48477 40123 4 683682 59222 78963 = true := by
  decide +kernel

private theorem partL636k17h17_72 : entry false policyL636k17h17 17 17 40123 23301 4 548518 59222 78963 = true := by
  decide +kernel

private theorem chainL636k17h17_73 : ChainAt false policyL636k17h17 17 17 23301 59222 78963 :=
  ChainAt.close (by decide +kernel : min 78963 (Maple.exteriorCost 23301) < 59222)

private theorem chainL636k17h17_62 : ChainAt false policyL636k17h17 17 17 55564 39481 78963 :=
  ChainAt.split (mid:=59222) (ChainAt.cons partL636k17h17_63 (ChainAt.cons partL636k17h17_64 (ChainAt.cons partL636k17h17_65 (ChainAt.cons partL636k17h17_66 (ChainAt.cons partL636k17h17_67 (ChainAt.endAt partL636k17h17_68)))))) (ChainAt.cons partL636k17h17_69 (ChainAt.cons partL636k17h17_70 (ChainAt.cons partL636k17h17_71 (ChainAt.cons partL636k17h17_72 (chainL636k17h17_73)))))

private theorem chainL636k17h17_58 : ChainAt false policyL636k17h17 17 17 57043 39481 78963 :=
  ChainAt.cons partL636k17h17_58 (ChainAt.cons partL636k17h17_59 (ChainAt.cons partL636k17h17_60 (ChainAt.cons partL636k17h17_61 (chainL636k17h17_62))))

private theorem chainL636k17h17_20 : ChainAt false policyL636k17h17 17 17 63598 0 78963 :=
  ChainAt.split (mid:=39481) (ChainAt.cons partL636k17h17_21 (ChainAt.cons partL636k17h17_22 (ChainAt.cons partL636k17h17_23 (ChainAt.cons partL636k17h17_24 (ChainAt.cons partL636k17h17_25 (chainL636k17h17_26)))))) (ChainAt.cons partL636k17h17_52 (ChainAt.cons partL636k17h17_53 (ChainAt.cons partL636k17h17_54 (ChainAt.cons partL636k17h17_55 (ChainAt.cons partL636k17h17_56 (ChainAt.cons partL636k17h17_57 (chainL636k17h17_58)))))))

private theorem partL636k17h17_74 : entry false policyL636k17h17 17 17 72728 68603 4 907375 78963 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_75 : entry false policyL636k17h17 17 17 68603 65587 4 861759 78963 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_76 : entry false policyL636k17h17 17 17 65587 63010 5 826431 78963 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_77 : entry false policyL636k17h17 17 17 63010 60101 5 794687 78963 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_78 : entry false policyL636k17h17 17 17 60101 57099 5 756823 78963 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_79 : entry false policyL636k17h17 17 17 57099 53765 5 715041 78963 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_80 : entry false policyL636k17h17 17 17 53765 49387 4 664592 78963 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_81 : entry false policyL636k17h17 17 17 49387 40053 4 589412 78963 1000000 = true := by
  decide +kernel

private theorem partL636k17h17_82 : entry false policyL636k17h17 17 17 40053 18475 4 345748 78963 1000000 = true := by
  decide +kernel

private theorem chainL636k17h17_83 : ChainAt false policyL636k17h17 17 17 18475 78963 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 18475) < 78963)

private theorem chainL636k17h17_13 : ChainAt false policyL636k17h17 17 17 72728 0 1000000 :=
  ChainAt.split (mid:=78963) (ChainAt.cons partL636k17h17_14 (ChainAt.cons partL636k17h17_15 (ChainAt.cons partL636k17h17_16 (ChainAt.cons partL636k17h17_17 (ChainAt.cons partL636k17h17_18 (ChainAt.cons partL636k17h17_19 (chainL636k17h17_20))))))) (ChainAt.cons partL636k17h17_74 (ChainAt.cons partL636k17h17_75 (ChainAt.cons partL636k17h17_76 (ChainAt.cons partL636k17h17_77 (ChainAt.cons partL636k17h17_78 (ChainAt.cons partL636k17h17_79 (ChainAt.cons partL636k17h17_80 (ChainAt.cons partL636k17h17_81 (ChainAt.cons partL636k17h17_82 (chainL636k17h17_83))))))))))

private theorem coverL636k17h17 : Covers false policyL636k17h17 17 17 :=
  ChainAt.cons partL636k17h17_0 (ChainAt.cons partL636k17h17_1 (ChainAt.cons partL636k17h17_2 (ChainAt.cons partL636k17h17_3 (ChainAt.cons partL636k17h17_4 (ChainAt.cons partL636k17h17_5 (ChainAt.cons partL636k17h17_6 (ChainAt.cons partL636k17h17_7 (ChainAt.cons partL636k17h17_8 (ChainAt.cons partL636k17h17_9 (ChainAt.cons partL636k17h17_10 (ChainAt.cons partL636k17h17_11 (ChainAt.cons partL636k17h17_12 (chainL636k17h17_13)))))))))))))

theorem rangeL636k17h17 : Section 636 639 17 17 :=
  section_of (p:=9659) (u:=101333) (P:=40642) coverL636k17h17 tollL636k17h17 gainL636k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseLiteCheck
