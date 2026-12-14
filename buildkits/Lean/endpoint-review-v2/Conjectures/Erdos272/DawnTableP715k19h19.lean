module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 715 to 727, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP715k19h19 : Mid.Policy := ⟨715, 727, 8, 5, 9293, 98191, false⟩

private theorem gainP715k19h19 : WorstPoint.Gram.checkGain false 19 40654 715 13 = true := by
  decide +kernel

private theorem tollP715k19h19 : WorstPoint.hitToll policyP715k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP715k19h19_0 : entry false policyP715k19h19 19 19 254000 145878 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_1 : entry false policyP715k19h19 19 19 145878 121161 4 1530961 0 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_2 : entry false policyP715k19h19 19 19 121161 105462 4 1395529 0 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_3 : entry false policyP715k19h19 19 19 105462 94357 5 1302199 0 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_4 : entry false policyP715k19h19 19 19 94357 87222 5 1231905 0 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_5 : entry false policyP715k19h19 19 19 87222 82763 5 1184537 0 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_6 : entry false policyP715k19h19 19 19 82763 79850 5 1153945 0 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_7 : entry false policyP715k19h19 19 19 79850 77900 5 1133511 0 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_8 : entry false policyP715k19h19 19 19 77900 76636 5 1119625 0 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_9 : entry false policyP715k19h19 19 19 76636 75862 5 1110531 0 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_10 : entry false policyP715k19h19 19 19 75862 75413 5 1104925 0 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_11 : entry false policyP715k19h19 19 19 75413 74961 5 1101659 0 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_12 : entry false policyP715k19h19 19 19 74961 74690 5 1098363 0 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_14 : entry false policyP715k19h19 19 19 74690 70319 5 1096381 0 81300 = true := by
  decide +kernel

private theorem partP715k19h19_15 : entry false policyP715k19h19 19 19 70319 67867 5 1063911 0 81300 = true := by
  decide +kernel

private theorem partP715k19h19_16 : entry false policyP715k19h19 19 19 67867 66434 5 1045253 0 81300 = true := by
  decide +kernel

private theorem partP715k19h19_17 : entry false policyP715k19h19 19 19 66434 65642 5 1034193 0 81300 = true := by
  decide +kernel

private theorem partP715k19h19_18 : entry false policyP715k19h19 19 19 65642 64976 5 1028029 0 81300 = true := by
  decide +kernel

private theorem partP715k19h19_19 : entry false policyP715k19h19 19 19 64976 64610 5 1022817 0 81300 = true := by
  decide +kernel

private theorem partP715k19h19_21 : entry false policyP715k19h19 19 19 64610 62202 5 1019941 0 40650 = true := by
  decide +kernel

private theorem partP715k19h19_22 : entry false policyP715k19h19 19 19 62202 58319 4 1000814 0 40650 = true := by
  decide +kernel

private theorem partP715k19h19_23 : entry false policyP715k19h19 19 19 58319 51928 4 969174 0 40650 = true := by
  decide +kernel

private theorem partP715k19h19_24 : entry false policyP715k19h19 19 19 51928 41232 4 914710 0 40650 = true := by
  decide +kernel

private theorem partP715k19h19_25 : entry false policyP715k19h19 19 19 41232 23112 4 815428 0 40650 = true := by
  decide +kernel

private theorem partP715k19h19_26 : entry false policyP715k19h19 19 19 23112 0 3 611306 0 40650 = true := by
  decide +kernel

private theorem partP715k19h19_27 : entry false policyP715k19h19 19 19 64610 63779 5 1019941 40650 81300 = true := by
  decide +kernel

private theorem partP715k19h19_28 : entry false policyP715k19h19 19 19 63779 62671 4 1013382 40650 81300 = true := by
  decide +kernel

private theorem partP715k19h19_29 : entry false policyP715k19h19 19 19 62671 60857 4 1004568 40650 81300 = true := by
  decide +kernel

private theorem partP715k19h19_30 : entry false policyP715k19h19 19 19 60857 57920 4 989970 40650 81300 = true := by
  decide +kernel

private theorem partP715k19h19_31 : entry false policyP715k19h19 19 19 57920 53145 4 965864 40650 81300 = true := by
  decide +kernel

private theorem partP715k19h19_32 : entry false policyP715k19h19 19 19 53145 45414 4 925328 40650 81300 = true := by
  decide +kernel

private theorem partP715k19h19_33 : entry false policyP715k19h19 19 19 45414 32546 4 855624 40650 81300 = true := by
  decide +kernel

private theorem partP715k19h19_34 : entry false policyP715k19h19 19 19 32546 9106 4 724822 40650 81300 = true := by
  decide +kernel

private theorem chainP715k19h19_35 : ChainAt false policyP715k19h19 19 19 9106 40650 81300 :=
  ChainAt.close (by decide +kernel : min 81300 (Maple.exteriorCost 9106) < 40650)

private theorem chainP715k19h19_33 : ChainAt false policyP715k19h19 19 19 45414 40650 81300 :=
  ChainAt.cons partP715k19h19_33 (ChainAt.cons partP715k19h19_34 (chainP715k19h19_35))

private theorem chainP715k19h19_20 : ChainAt false policyP715k19h19 19 19 64610 0 81300 :=
  ChainAt.split (mid:=40650) (ChainAt.cons partP715k19h19_21 (ChainAt.cons partP715k19h19_22 (ChainAt.cons partP715k19h19_23 (ChainAt.cons partP715k19h19_24 (ChainAt.cons partP715k19h19_25 (ChainAt.endAt partP715k19h19_26)))))) (ChainAt.cons partP715k19h19_27 (ChainAt.cons partP715k19h19_28 (ChainAt.cons partP715k19h19_29 (ChainAt.cons partP715k19h19_30 (ChainAt.cons partP715k19h19_31 (ChainAt.cons partP715k19h19_32 (chainP715k19h19_33)))))))

private theorem partP715k19h19_36 : entry false policyP715k19h19 19 19 74690 73289 5 1096381 81300 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_37 : entry false policyP715k19h19 19 19 73289 72171 5 1086079 81300 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_38 : entry false policyP715k19h19 19 19 72171 71370 5 1077789 81300 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_39 : entry false policyP715k19h19 19 19 71370 70821 5 1071809 81300 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_40 : entry false policyP715k19h19 19 19 70821 70369 5 1067691 81300 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_41 : entry false policyP715k19h19 19 19 70369 70053 5 1064289 81300 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_43 : entry false policyP715k19h19 19 19 70053 67985 5 1061903 81300 116449 = true := by
  decide +kernel

private theorem partP715k19h19_44 : entry false policyP715k19h19 19 19 67985 66594 5 1046159 81300 116449 = true := by
  decide +kernel

private theorem partP715k19h19_45 : entry false policyP715k19h19 19 19 66594 65724 5 1035435 81300 116449 = true := by
  decide +kernel

private theorem partP715k19h19_46 : entry false policyP715k19h19 19 19 65724 64925 5 1028669 81300 116449 = true := by
  decide +kernel

private theorem partP715k19h19_47 : entry false policyP715k19h19 19 19 64925 64467 5 1022417 81300 116449 = true := by
  decide +kernel

private theorem partP715k19h19_48 : entry false policyP715k19h19 19 19 64467 64175 5 1018817 81300 116449 = true := by
  decide +kernel

private theorem partP715k19h19_50 : entry false policyP715k19h19 19 19 64175 62798 5 1016513 81300 98874 = true := by
  decide +kernel

private theorem partP715k19h19_51 : entry false policyP715k19h19 19 19 62798 60906 4 1005582 81300 98874 = true := by
  decide +kernel

private theorem partP715k19h19_52 : entry false policyP715k19h19 19 19 60906 57817 4 990366 81300 98874 = true := by
  decide +kernel

private theorem partP715k19h19_53 : entry false policyP715k19h19 19 19 57817 52751 4 965008 81300 98874 = true := by
  decide +kernel

private theorem partP715k19h19_54 : entry false policyP715k19h19 19 19 52751 44294 4 921904 81300 98874 = true := by
  decide +kernel

private theorem partP715k19h19_55 : entry false policyP715k19h19 19 19 44294 28884 4 845046 81300 98874 = true := by
  decide +kernel

private theorem chainP715k19h19_56 : ChainAt false policyP715k19h19 19 19 28884 81300 98874 :=
  ChainAt.close (by decide +kernel : min 98874 (Maple.exteriorCost 28884) < 81300)

private theorem partP715k19h19_57 : entry false policyP715k19h19 19 19 64175 62660 5 1016513 98874 116449 = true := by
  decide +kernel

private theorem partP715k19h19_58 : entry false policyP715k19h19 19 19 62660 60857 4 1004480 98874 116449 = true := by
  decide +kernel

private theorem partP715k19h19_59 : entry false policyP715k19h19 19 19 60857 57873 4 989970 98874 116449 = true := by
  decide +kernel

private theorem partP715k19h19_60 : entry false policyP715k19h19 19 19 57873 52861 4 965474 98874 116449 = true := by
  decide +kernel

private theorem partP715k19h19_61 : entry false policyP715k19h19 19 19 52861 43856 4 922862 98874 116449 = true := by
  decide +kernel

private theorem chainP715k19h19_62 : ChainAt false policyP715k19h19 19 19 43856 98874 116449 :=
  ChainAt.close (by decide +kernel : min 116449 (Maple.exteriorCost 43856) < 98874)

private theorem chainP715k19h19_49 : ChainAt false policyP715k19h19 19 19 64175 81300 116449 :=
  ChainAt.split (mid:=98874) (ChainAt.cons partP715k19h19_50 (ChainAt.cons partP715k19h19_51 (ChainAt.cons partP715k19h19_52 (ChainAt.cons partP715k19h19_53 (ChainAt.cons partP715k19h19_54 (ChainAt.cons partP715k19h19_55 (chainP715k19h19_56))))))) (ChainAt.cons partP715k19h19_57 (ChainAt.cons partP715k19h19_58 (ChainAt.cons partP715k19h19_59 (ChainAt.cons partP715k19h19_60 (ChainAt.cons partP715k19h19_61 (chainP715k19h19_62))))))

private theorem partP715k19h19_63 : entry false policyP715k19h19 19 19 70053 67775 5 1061903 116449 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_64 : entry false policyP715k19h19 19 19 67775 65635 5 1044547 116449 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_65 : entry false policyP715k19h19 19 19 65635 63508 5 1027975 116449 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_66 : entry false policyP715k19h19 19 19 63508 61517 5 1011233 116449 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_67 : entry false policyP715k19h19 19 19 61517 58415 4 995306 116449 1000000 = true := by
  decide +kernel

private theorem partP715k19h19_68 : entry false policyP715k19h19 19 19 58415 52453 4 969968 116449 1000000 = true := by
  decide +kernel

private theorem chainP715k19h19_69 : ChainAt false policyP715k19h19 19 19 52453 116449 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 52453) < 116449)

private theorem chainP715k19h19_42 : ChainAt false policyP715k19h19 19 19 70053 81300 1000000 :=
  ChainAt.split (mid:=116449) (ChainAt.cons partP715k19h19_43 (ChainAt.cons partP715k19h19_44 (ChainAt.cons partP715k19h19_45 (ChainAt.cons partP715k19h19_46 (ChainAt.cons partP715k19h19_47 (ChainAt.cons partP715k19h19_48 (chainP715k19h19_49))))))) (ChainAt.cons partP715k19h19_63 (ChainAt.cons partP715k19h19_64 (ChainAt.cons partP715k19h19_65 (ChainAt.cons partP715k19h19_66 (ChainAt.cons partP715k19h19_67 (ChainAt.cons partP715k19h19_68 (chainP715k19h19_69)))))))

private theorem chainP715k19h19_13 : ChainAt false policyP715k19h19 19 19 74690 0 1000000 :=
  ChainAt.split (mid:=81300) (ChainAt.cons partP715k19h19_14 (ChainAt.cons partP715k19h19_15 (ChainAt.cons partP715k19h19_16 (ChainAt.cons partP715k19h19_17 (ChainAt.cons partP715k19h19_18 (ChainAt.cons partP715k19h19_19 (chainP715k19h19_20))))))) (ChainAt.cons partP715k19h19_36 (ChainAt.cons partP715k19h19_37 (ChainAt.cons partP715k19h19_38 (ChainAt.cons partP715k19h19_39 (ChainAt.cons partP715k19h19_40 (ChainAt.cons partP715k19h19_41 (chainP715k19h19_42)))))))

private theorem coverP715k19h19 : Covers false policyP715k19h19 19 19 :=
  ChainAt.cons partP715k19h19_0 (ChainAt.cons partP715k19h19_1 (ChainAt.cons partP715k19h19_2 (ChainAt.cons partP715k19h19_3 (ChainAt.cons partP715k19h19_4 (ChainAt.cons partP715k19h19_5 (ChainAt.cons partP715k19h19_6 (ChainAt.cons partP715k19h19_7 (ChainAt.cons partP715k19h19_8 (ChainAt.cons partP715k19h19_9 (ChainAt.cons partP715k19h19_10 (ChainAt.cons partP715k19h19_11 (ChainAt.cons partP715k19h19_12 (chainP715k19h19_13)))))))))))))

theorem rangeP715k19h19 : Section false 715 727 19 19 :=
  section_of (p:=9293) (u:=98191) (P:=40654) coverP715k19h19 tollP715k19h19 gainP715k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
