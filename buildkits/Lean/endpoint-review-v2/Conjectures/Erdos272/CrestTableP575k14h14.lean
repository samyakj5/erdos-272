module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 575 to 631, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP575k14h14 : Mid.Policy := ⟨575, 631, 8, 5, 9497, 95071, false⟩

private theorem gainP575k14h14 : WorstPoint.Gram.checkGain false 14 28097 575 57 = true := by
  decide +kernel

private theorem tollP575k14h14 : WorstPoint.crestToll policyP575k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP575k14h14_0 : entry false policyP575k14h14 14 14 254000 159702 2 999 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_1 : entry false policyP575k14h14 14 14 159702 130466 3 1602021 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_2 : entry false policyP575k14h14 14 14 130466 113564 3 1448315 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_3 : entry false policyP575k14h14 14 14 113564 95724 3 1351483 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_4 : entry false policyP575k14h14 14 14 95724 83099 3 1241083 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_5 : entry false policyP575k14h14 14 14 83099 74166 3 1156587 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_6 : entry false policyP575k14h14 14 14 74166 67899 3 1092849 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_7 : entry false policyP575k14h14 14 14 67899 63772 3 1045809 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_8 : entry false policyP575k14h14 14 14 63772 60893 3 1013637 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_9 : entry false policyP575k14h14 14 14 60893 58948 3 990573 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_10 : entry false policyP575k14h14 14 14 58948 57598 3 974681 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_11 : entry false policyP575k14h14 14 14 57598 56679 3 963495 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_12 : entry false policyP575k14h14 14 14 56679 56017 3 955807 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_13 : entry false policyP575k14h14 14 14 56017 55544 4 950229 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_14 : entry false policyP575k14h14 14 14 55544 55086 4 946223 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_15 : entry false policyP575k14h14 14 14 55086 54663 4 942329 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_16 : entry false policyP575k14h14 14 14 54663 54289 4 938717 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_17 : entry false policyP575k14h14 14 14 54289 53940 4 935513 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_18 : entry false policyP575k14h14 14 14 53940 53554 4 932511 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_19 : entry false policyP575k14h14 14 14 53554 53205 4 929181 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_20 : entry false policyP575k14h14 14 14 53205 52864 4 926161 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_21 : entry false policyP575k14h14 14 14 52864 52542 4 923199 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_22 : entry false policyP575k14h14 14 14 52542 52260 4 920393 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_23 : entry false policyP575k14h14 14 14 52260 51877 4 917929 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_24 : entry false policyP575k14h14 14 14 51877 51530 4 914573 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_25 : entry false policyP575k14h14 14 14 51530 51231 4 911521 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_26 : entry false policyP575k14h14 14 14 51231 50950 4 908883 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_27 : entry false policyP575k14h14 14 14 50950 50693 4 906397 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_28 : entry false policyP575k14h14 14 14 50693 50449 4 904117 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_29 : entry false policyP575k14h14 14 14 50449 50223 4 901947 0 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_31 : entry false policyP575k14h14 14 14 50223 46047 4 899931 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_32 : entry false policyP575k14h14 14 14 46047 42653 4 861855 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_33 : entry false policyP575k14h14 14 14 42653 39916 4 829617 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_34 : entry false policyP575k14h14 14 14 39916 37579 4 802671 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_35 : entry false policyP575k14h14 14 14 37579 35527 4 778925 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_36 : entry false policyP575k14h14 14 14 35527 33824 4 757457 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_37 : entry false policyP575k14h14 14 14 33824 32236 4 739165 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_38 : entry false policyP575k14h14 14 14 32236 30968 4 721687 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_39 : entry false policyP575k14h14 14 14 30968 29866 4 707421 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_40 : entry false policyP575k14h14 14 14 29866 28871 4 694783 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_41 : entry false policyP575k14h14 14 14 28871 27964 4 683171 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_42 : entry false policyP575k14h14 14 14 27964 27167 4 672409 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_43 : entry false policyP575k14h14 14 14 27167 26516 4 662809 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_44 : entry false policyP575k14h14 14 14 26516 25955 4 654861 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_45 : entry false policyP575k14h14 14 14 25955 25446 4 647935 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_46 : entry false policyP575k14h14 14 14 25446 24892 4 641585 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_47 : entry false policyP575k14h14 14 14 24892 24328 4 634599 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_48 : entry false policyP575k14h14 14 14 24328 23750 4 627409 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_49 : entry false policyP575k14h14 14 14 23750 23158 4 619953 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_50 : entry false policyP575k14h14 14 14 23158 22523 4 612223 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_51 : entry false policyP575k14h14 14 14 22523 21879 4 603819 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_52 : entry false policyP575k14h14 14 14 21879 21162 4 595175 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_53 : entry false policyP575k14h14 14 14 21162 20447 4 585399 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_54 : entry false policyP575k14h14 14 14 20447 19695 4 575485 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_55 : entry false policyP575k14h14 14 14 19695 18897 4 564867 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_56 : entry false policyP575k14h14 14 14 18897 18069 4 553377 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_57 : entry false policyP575k14h14 14 14 18069 17192 4 541195 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_58 : entry false policyP575k14h14 14 14 17192 16237 3 527984 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_59 : entry false policyP575k14h14 14 14 16237 13036 3 513208 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_60 : entry false policyP575k14h14 14 14 13036 1992 3 460212 0 53036 = true := by
  decide +kernel

private theorem partP575k14h14_61 : entry false policyP575k14h14 14 14 1992 0 2 182038 0 53036 = true := by
  decide +kernel

private theorem chainP575k14h14_55 : ChainAt false policyP575k14h14 14 14 19695 0 53036 :=
  ChainAt.cons partP575k14h14_55 (ChainAt.cons partP575k14h14_56 (ChainAt.cons partP575k14h14_57 (ChainAt.cons partP575k14h14_58 (ChainAt.cons partP575k14h14_59 (ChainAt.cons partP575k14h14_60 (ChainAt.endAt partP575k14h14_61))))))

private theorem chainP575k14h14_41 : ChainAt false policyP575k14h14 14 14 28871 0 53036 :=
  ChainAt.cons partP575k14h14_41 (ChainAt.cons partP575k14h14_42 (ChainAt.cons partP575k14h14_43 (ChainAt.cons partP575k14h14_44 (ChainAt.cons partP575k14h14_45 (ChainAt.cons partP575k14h14_46 (ChainAt.cons partP575k14h14_47 (ChainAt.cons partP575k14h14_48 (ChainAt.cons partP575k14h14_49 (ChainAt.cons partP575k14h14_50 (ChainAt.cons partP575k14h14_51 (ChainAt.cons partP575k14h14_52 (ChainAt.cons partP575k14h14_53 (ChainAt.cons partP575k14h14_54 (chainP575k14h14_55))))))))))))))

private theorem partP575k14h14_62 : entry false policyP575k14h14 14 14 50223 44632 4 734509 53036 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_63 : entry false policyP575k14h14 14 14 44632 38303 4 658287 53036 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_64 : entry false policyP575k14h14 14 14 38303 30683 4 556587 53036 1000000 = true := by
  decide +kernel

private theorem partP575k14h14_65 : entry false policyP575k14h14 14 14 30683 20035 4 388675 53036 1000000 = true := by
  decide +kernel

private theorem chainP575k14h14_66 : ChainAt false policyP575k14h14 14 14 20035 53036 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 20035) < 53036)

private theorem chainP575k14h14_30 : ChainAt false policyP575k14h14 14 14 50223 0 1000000 :=
  ChainAt.split (mid:=53036) (ChainAt.cons partP575k14h14_31 (ChainAt.cons partP575k14h14_32 (ChainAt.cons partP575k14h14_33 (ChainAt.cons partP575k14h14_34 (ChainAt.cons partP575k14h14_35 (ChainAt.cons partP575k14h14_36 (ChainAt.cons partP575k14h14_37 (ChainAt.cons partP575k14h14_38 (ChainAt.cons partP575k14h14_39 (ChainAt.cons partP575k14h14_40 (chainP575k14h14_41))))))))))) (ChainAt.cons partP575k14h14_62 (ChainAt.cons partP575k14h14_63 (ChainAt.cons partP575k14h14_64 (ChainAt.cons partP575k14h14_65 (chainP575k14h14_66)))))

private theorem chainP575k14h14_27 : ChainAt false policyP575k14h14 14 14 50950 0 1000000 :=
  ChainAt.cons partP575k14h14_27 (ChainAt.cons partP575k14h14_28 (ChainAt.cons partP575k14h14_29 (chainP575k14h14_30)))

private theorem chainP575k14h14_13 : ChainAt false policyP575k14h14 14 14 56017 0 1000000 :=
  ChainAt.cons partP575k14h14_13 (ChainAt.cons partP575k14h14_14 (ChainAt.cons partP575k14h14_15 (ChainAt.cons partP575k14h14_16 (ChainAt.cons partP575k14h14_17 (ChainAt.cons partP575k14h14_18 (ChainAt.cons partP575k14h14_19 (ChainAt.cons partP575k14h14_20 (ChainAt.cons partP575k14h14_21 (ChainAt.cons partP575k14h14_22 (ChainAt.cons partP575k14h14_23 (ChainAt.cons partP575k14h14_24 (ChainAt.cons partP575k14h14_25 (ChainAt.cons partP575k14h14_26 (chainP575k14h14_27))))))))))))))

private theorem coverP575k14h14 : Covers false policyP575k14h14 14 14 :=
  ChainAt.cons partP575k14h14_0 (ChainAt.cons partP575k14h14_1 (ChainAt.cons partP575k14h14_2 (ChainAt.cons partP575k14h14_3 (ChainAt.cons partP575k14h14_4 (ChainAt.cons partP575k14h14_5 (ChainAt.cons partP575k14h14_6 (ChainAt.cons partP575k14h14_7 (ChainAt.cons partP575k14h14_8 (ChainAt.cons partP575k14h14_9 (ChainAt.cons partP575k14h14_10 (ChainAt.cons partP575k14h14_11 (ChainAt.cons partP575k14h14_12 (chainP575k14h14_13)))))))))))))

theorem rangeP575k14h14 : Section false 575 631 14 14 :=
  section_of (p:=9497) (u:=95071) (P:=28097) coverP575k14h14 tollP575k14h14 gainP575k14h14
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
