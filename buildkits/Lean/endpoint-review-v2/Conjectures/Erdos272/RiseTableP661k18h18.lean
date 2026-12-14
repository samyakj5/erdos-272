module

public import Conjectures.Erdos272.RiseForceChain

/-! Refined column bounds for boards 661 to 689, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP661k18h18 : Mid.Policy := ⟨661, 689, 8, 5, 9655, 97846, false⟩

private theorem gainP661k18h18 : WorstPoint.Gram.checkGain false 18 37850 661 29 = true := by
  decide +kernel

private theorem tollP661k18h18 : WorstPoint.hitToll policyP661k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP661k18h18_0 : entry false policyP661k18h18 18 18 254000 154910 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_1 : entry false policyP661k18h18 18 18 154910 129481 4 1577547 0 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_2 : entry false policyP661k18h18 18 18 129481 116731 4 1442541 0 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_3 : entry false policyP661k18h18 18 18 116731 102812 4 1369839 0 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_4 : entry false policyP661k18h18 18 18 102812 93645 4 1285775 0 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_5 : entry false policyP661k18h18 18 18 93645 87892 4 1227261 0 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_6 : entry false policyP661k18h18 18 18 87892 84270 4 1189065 0 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_7 : entry false policyP661k18h18 18 18 84270 82050 4 1164373 0 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_8 : entry false policyP661k18h18 18 18 82050 80427 4 1148977 0 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_9 : entry false policyP661k18h18 18 18 80427 79373 5 1137589 0 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_10 : entry false policyP661k18h18 18 18 79373 78387 5 1130131 0 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_11 : entry false policyP661k18h18 18 18 78387 77646 5 1123109 0 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_12 : entry false policyP661k18h18 18 18 77646 77076 5 1117803 0 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_13 : entry false policyP661k18h18 18 18 77076 76677 5 1113705 0 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_14 : entry false policyP661k18h18 18 18 76677 76367 5 1110827 0 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_15 : entry false policyP661k18h18 18 18 76367 76135 5 1108585 0 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_17 : entry false policyP661k18h18 18 18 76135 71206 5 1106905 0 83029 = true := by
  decide +kernel

private theorem partP661k18h18_18 : entry false policyP661k18h18 18 18 71206 67968 5 1070581 0 83029 = true := by
  decide +kernel

private theorem partP661k18h18_19 : entry false policyP661k18h18 18 18 67968 65964 5 1046029 0 83029 = true := by
  decide +kernel

private theorem partP661k18h18_20 : entry false policyP661k18h18 18 18 65964 64388 5 1030541 0 83029 = true := by
  decide +kernel

private theorem partP661k18h18_21 : entry false policyP661k18h18 18 18 64388 63430 5 1018193 0 83029 = true := by
  decide +kernel

private theorem partP661k18h18_22 : entry false policyP661k18h18 18 18 63430 62862 5 1010615 0 83029 = true := by
  decide +kernel

private theorem partP661k18h18_23 : entry false policyP661k18h18 18 18 62862 62524 5 1006093 0 83029 = true := by
  decide +kernel

private theorem partP661k18h18_24 : entry false policyP661k18h18 18 18 62524 62281 5 1003393 0 83029 = true := by
  decide +kernel

private theorem partP661k18h18_26 : entry false policyP661k18h18 18 18 62281 59656 5 1001449 0 41514 = true := by
  decide +kernel

private theorem partP661k18h18_27 : entry false policyP661k18h18 18 18 59656 57931 5 980185 0 41514 = true := by
  decide +kernel

private theorem partP661k18h18_28 : entry false policyP661k18h18 18 18 57931 56824 5 965957 0 41514 = true := by
  decide +kernel

private theorem partP661k18h18_29 : entry false policyP661k18h18 18 18 56824 56093 5 956713 0 41514 = true := by
  decide +kernel

private theorem partP661k18h18_30 : entry false policyP661k18h18 18 18 56093 55614 4 950560 0 41514 = true := by
  decide +kernel

private theorem partP661k18h18_31 : entry false policyP661k18h18 18 18 55614 54780 4 946506 0 41514 = true := by
  decide +kernel

private theorem partP661k18h18_32 : entry false policyP661k18h18 18 18 54780 53290 4 939406 0 41514 = true := by
  decide +kernel

private theorem partP661k18h18_33 : entry false policyP661k18h18 18 18 53290 50714 4 926586 0 41514 = true := by
  decide +kernel

private theorem partP661k18h18_34 : entry false policyP661k18h18 18 18 50714 46259 4 903992 0 41514 = true := by
  decide +kernel

private theorem partP661k18h18_35 : entry false policyP661k18h18 18 18 46259 38491 4 863518 0 41514 = true := by
  decide +kernel

private theorem partP661k18h18_36 : entry false policyP661k18h18 18 18 38491 24510 4 787966 0 41514 = true := by
  decide +kernel

private theorem partP661k18h18_37 : entry false policyP661k18h18 18 18 24510 0 4 629428 0 41514 = true := by
  decide +kernel

private theorem chainP661k18h18_27 : ChainAt false policyP661k18h18 18 18 59656 0 41514 :=
  ChainAt.cons partP661k18h18_27 (ChainAt.cons partP661k18h18_28 (ChainAt.cons partP661k18h18_29 (ChainAt.cons partP661k18h18_30 (ChainAt.cons partP661k18h18_31 (ChainAt.cons partP661k18h18_32 (ChainAt.cons partP661k18h18_33 (ChainAt.cons partP661k18h18_34 (ChainAt.cons partP661k18h18_35 (ChainAt.cons partP661k18h18_36 (ChainAt.endAt partP661k18h18_37))))))))))

private theorem partP661k18h18_38 : entry false policyP661k18h18 18 18 62281 59429 5 905545 41514 83029 = true := by
  decide +kernel

private theorem partP661k18h18_39 : entry false policyP661k18h18 18 18 59429 57394 5 877207 41514 83029 = true := by
  decide +kernel

private theorem partP661k18h18_40 : entry false policyP661k18h18 18 18 57394 55979 5 856351 41514 83029 = true := by
  decide +kernel

private theorem partP661k18h18_41 : entry false policyP661k18h18 18 18 55979 54929 5 841509 41514 83029 = true := by
  decide +kernel

private theorem partP661k18h18_42 : entry false policyP661k18h18 18 18 54929 54152 5 830303 41514 83029 = true := by
  decide +kernel

private theorem partP661k18h18_43 : entry false policyP661k18h18 18 18 54152 52904 4 821902 41514 83029 = true := by
  decide +kernel

private theorem partP661k18h18_44 : entry false policyP661k18h18 18 18 52904 50780 4 808202 41514 83029 = true := by
  decide +kernel

private theorem partP661k18h18_45 : entry false policyP661k18h18 18 18 50780 47092 4 784270 41514 83029 = true := by
  decide +kernel

private theorem partP661k18h18_46 : entry false policyP661k18h18 18 18 47092 40615 4 740640 41514 83029 = true := by
  decide +kernel

private theorem partP661k18h18_47 : entry false policyP661k18h18 18 18 40615 29035 4 655984 41514 83029 = true := by
  decide +kernel

private theorem partP661k18h18_48 : entry false policyP661k18h18 18 18 29035 5114 4 459514 41514 83029 = true := by
  decide +kernel

private theorem chainP661k18h18_49 : ChainAt false policyP661k18h18 18 18 5114 41514 83029 :=
  ChainAt.close (by decide +kernel : min 83029 (Maple.exteriorCost 5114) < 41514)

private theorem chainP661k18h18_39 : ChainAt false policyP661k18h18 18 18 59429 41514 83029 :=
  ChainAt.cons partP661k18h18_39 (ChainAt.cons partP661k18h18_40 (ChainAt.cons partP661k18h18_41 (ChainAt.cons partP661k18h18_42 (ChainAt.cons partP661k18h18_43 (ChainAt.cons partP661k18h18_44 (ChainAt.cons partP661k18h18_45 (ChainAt.cons partP661k18h18_46 (ChainAt.cons partP661k18h18_47 (ChainAt.cons partP661k18h18_48 (chainP661k18h18_49))))))))))

private theorem chainP661k18h18_25 : ChainAt false policyP661k18h18 18 18 62281 0 83029 :=
  ChainAt.split (mid:=41514) (ChainAt.cons partP661k18h18_26 (chainP661k18h18_27)) (ChainAt.cons partP661k18h18_38 (chainP661k18h18_39))

private theorem partP661k18h18_50 : entry false policyP661k18h18 18 18 76135 70593 5 931823 83029 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_51 : entry false policyP661k18h18 18 18 70593 65557 5 871279 83029 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_52 : entry false policyP661k18h18 18 18 65557 60896 5 811331 83029 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_53 : entry false policyP661k18h18 18 18 60896 56503 5 750361 83029 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_54 : entry false policyP661k18h18 18 18 56503 52135 5 686359 83029 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_55 : entry false policyP661k18h18 18 18 52135 47339 4 613672 83029 1000000 = true := by
  decide +kernel

private theorem partP661k18h18_56 : entry false policyP661k18h18 18 18 47339 37522 5 516774 83029 1000000 = true := by
  decide +kernel

private theorem chainP661k18h18_57 : ChainAt false policyP661k18h18 18 18 37522 83029 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 37522) < 83029)

private theorem chainP661k18h18_16 : ChainAt false policyP661k18h18 18 18 76135 0 1000000 :=
  ChainAt.split (mid:=83029) (ChainAt.cons partP661k18h18_17 (ChainAt.cons partP661k18h18_18 (ChainAt.cons partP661k18h18_19 (ChainAt.cons partP661k18h18_20 (ChainAt.cons partP661k18h18_21 (ChainAt.cons partP661k18h18_22 (ChainAt.cons partP661k18h18_23 (ChainAt.cons partP661k18h18_24 (chainP661k18h18_25))))))))) (ChainAt.cons partP661k18h18_50 (ChainAt.cons partP661k18h18_51 (ChainAt.cons partP661k18h18_52 (ChainAt.cons partP661k18h18_53 (ChainAt.cons partP661k18h18_54 (ChainAt.cons partP661k18h18_55 (ChainAt.cons partP661k18h18_56 (chainP661k18h18_57))))))))

private theorem chainP661k18h18_13 : ChainAt false policyP661k18h18 18 18 77076 0 1000000 :=
  ChainAt.cons partP661k18h18_13 (ChainAt.cons partP661k18h18_14 (ChainAt.cons partP661k18h18_15 (chainP661k18h18_16)))

private theorem coverP661k18h18 : Covers false policyP661k18h18 18 18 :=
  ChainAt.cons partP661k18h18_0 (ChainAt.cons partP661k18h18_1 (ChainAt.cons partP661k18h18_2 (ChainAt.cons partP661k18h18_3 (ChainAt.cons partP661k18h18_4 (ChainAt.cons partP661k18h18_5 (ChainAt.cons partP661k18h18_6 (ChainAt.cons partP661k18h18_7 (ChainAt.cons partP661k18h18_8 (ChainAt.cons partP661k18h18_9 (ChainAt.cons partP661k18h18_10 (ChainAt.cons partP661k18h18_11 (ChainAt.cons partP661k18h18_12 (chainP661k18h18_13)))))))))))))

theorem rangeP661k18h18 : Section false 661 689 18 18 :=
  section_of (p:=9655) (u:=97846) (P:=37850) coverP661k18h18 tollP661k18h18 gainP661k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseForceCheck
