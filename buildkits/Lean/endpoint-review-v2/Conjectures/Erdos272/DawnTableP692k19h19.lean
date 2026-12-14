module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 692 to 693, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP692k19h19 : Mid.Policy := ⟨692, 693, 8, 5, 9536, 99166, false⟩

private theorem gainP692k19h19 : WorstPoint.Gram.checkGain false 19 41698 692 2 = true := by
  decide +kernel

private theorem tollP692k19h19 : WorstPoint.hitToll policyP692k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP692k19h19_0 : entry false policyP692k19h19 19 19 254000 147547 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_1 : entry false policyP692k19h19 19 19 147547 124509 4 1539675 0 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_2 : entry false policyP692k19h19 19 19 124509 110636 5 1414635 0 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_3 : entry false policyP692k19h19 19 19 110636 99727 5 1333681 0 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_4 : entry false policyP692k19h19 19 19 99727 92764 5 1266385 0 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_5 : entry false policyP692k19h19 19 19 92764 88563 5 1221489 0 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_6 : entry false policyP692k19h19 19 19 88563 85719 5 1193583 0 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_7 : entry false policyP692k19h19 19 19 85719 84064 5 1174315 0 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_8 : entry false policyP692k19h19 19 19 84064 82919 5 1162953 0 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_9 : entry false policyP692k19h19 19 19 82919 82207 5 1155029 0 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_10 : entry false policyP692k19h19 19 19 82207 81630 5 1150073 0 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_11 : entry false policyP692k19h19 19 19 81630 81346 5 1146041 0 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_13 : entry false policyP692k19h19 19 19 81346 76558 5 1144051 0 89325 = true := by
  decide +kernel

private theorem partP692k19h19_14 : entry false policyP692k19h19 19 19 76558 74122 5 1109967 0 89325 = true := by
  decide +kernel

private theorem partP692k19h19_15 : entry false policyP692k19h19 19 19 74122 72719 5 1092217 0 89325 = true := by
  decide +kernel

private theorem partP692k19h19_16 : entry false policyP692k19h19 19 19 72719 71982 5 1081861 0 89325 = true := by
  decide +kernel

private theorem partP692k19h19_17 : entry false policyP692k19h19 19 19 71982 71588 5 1076381 0 89325 = true := by
  decide +kernel

private theorem partP692k19h19_18 : entry false policyP692k19h19 19 19 71588 71226 5 1073439 0 89325 = true := by
  decide +kernel

private theorem partP692k19h19_20 : entry false policyP692k19h19 19 19 71226 68579 5 1070729 0 44662 = true := by
  decide +kernel

private theorem partP692k19h19_21 : entry false policyP692k19h19 19 19 68579 65516 4 1050704 0 44662 = true := by
  decide +kernel

private theorem partP692k19h19_22 : entry false policyP692k19h19 19 19 65516 60618 4 1027044 0 44662 = true := by
  decide +kernel

private theorem partP692k19h19_23 : entry false policyP692k19h19 19 19 60618 52792 4 988030 0 44662 = true := by
  decide +kernel

private theorem partP692k19h19_24 : entry false policyP692k19h19 19 19 52792 40136 4 922262 0 44662 = true := by
  decide +kernel

private theorem partP692k19h19_25 : entry false policyP692k19h19 19 19 40136 19019 4 804560 0 44662 = true := by
  decide +kernel

private theorem partP692k19h19_26 : entry false policyP692k19h19 19 19 19019 0 2 554838 0 44662 = true := by
  decide +kernel

private theorem partP692k19h19_27 : entry false policyP692k19h19 19 19 71226 70425 5 1070729 44662 89325 = true := by
  decide +kernel

private theorem partP692k19h19_28 : entry false policyP692k19h19 19 19 70425 70037 5 1064711 44662 89325 = true := by
  decide +kernel

private theorem partP692k19h19_29 : entry false policyP692k19h19 19 19 70037 69811 5 1061783 44662 89325 = true := by
  decide +kernel

private theorem partP692k19h19_30 : entry false policyP692k19h19 19 19 69811 69444 4 1060072 44662 89325 = true := by
  decide +kernel

private theorem partP692k19h19_31 : entry false policyP692k19h19 19 19 69444 68900 4 1057290 44662 89325 = true := by
  decide +kernel

private theorem partP692k19h19_32 : entry false policyP692k19h19 19 19 68900 68065 4 1053154 44662 89325 = true := by
  decide +kernel

private theorem partP692k19h19_33 : entry false policyP692k19h19 19 19 68065 66796 4 1046772 44662 89325 = true := by
  decide +kernel

private theorem partP692k19h19_34 : entry false policyP692k19h19 19 19 66796 64797 4 1036998 44662 89325 = true := by
  decide +kernel

private theorem partP692k19h19_35 : entry false policyP692k19h19 19 19 64797 61707 4 1021412 44662 89325 = true := by
  decide +kernel

private theorem partP692k19h19_36 : entry false policyP692k19h19 19 19 61707 56861 4 996836 44662 89325 = true := by
  decide +kernel

private theorem partP692k19h19_37 : entry false policyP692k19h19 19 19 56861 49220 4 957022 44662 89325 = true := by
  decide +kernel

private theorem partP692k19h19_38 : entry false policyP692k19h19 19 19 49220 37088 4 890624 44662 89325 = true := by
  decide +kernel

private theorem partP692k19h19_39 : entry false policyP692k19h19 19 19 37088 15964 4 773530 44662 89325 = true := by
  decide +kernel

private theorem chainP692k19h19_40 : ChainAt false policyP692k19h19 19 19 15964 44662 89325 :=
  ChainAt.close (by decide +kernel : min 89325 (Maple.exteriorCost 15964) < 44662)

private theorem chainP692k19h19_34 : ChainAt false policyP692k19h19 19 19 66796 44662 89325 :=
  ChainAt.cons partP692k19h19_34 (ChainAt.cons partP692k19h19_35 (ChainAt.cons partP692k19h19_36 (ChainAt.cons partP692k19h19_37 (ChainAt.cons partP692k19h19_38 (ChainAt.cons partP692k19h19_39 (chainP692k19h19_40))))))

private theorem chainP692k19h19_19 : ChainAt false policyP692k19h19 19 19 71226 0 89325 :=
  ChainAt.split (mid:=44662) (ChainAt.cons partP692k19h19_20 (ChainAt.cons partP692k19h19_21 (ChainAt.cons partP692k19h19_22 (ChainAt.cons partP692k19h19_23 (ChainAt.cons partP692k19h19_24 (ChainAt.cons partP692k19h19_25 (ChainAt.endAt partP692k19h19_26))))))) (ChainAt.cons partP692k19h19_27 (ChainAt.cons partP692k19h19_28 (ChainAt.cons partP692k19h19_29 (ChainAt.cons partP692k19h19_30 (ChainAt.cons partP692k19h19_31 (ChainAt.cons partP692k19h19_32 (ChainAt.cons partP692k19h19_33 (chainP692k19h19_34))))))))

private theorem chainP692k19h19_13 : ChainAt false policyP692k19h19 19 19 81346 0 89325 :=
  ChainAt.cons partP692k19h19_13 (ChainAt.cons partP692k19h19_14 (ChainAt.cons partP692k19h19_15 (ChainAt.cons partP692k19h19_16 (ChainAt.cons partP692k19h19_17 (ChainAt.cons partP692k19h19_18 (chainP692k19h19_19))))))

private theorem partP692k19h19_41 : entry false policyP692k19h19 19 19 81346 79968 5 1144051 89325 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_42 : entry false policyP692k19h19 19 19 79968 79151 5 1134347 89325 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_43 : entry false policyP692k19h19 19 19 79151 78632 5 1128553 89325 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_44 : entry false policyP692k19h19 19 19 78632 78223 5 1124857 89325 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_45 : entry false policyP692k19h19 19 19 78223 77940 5 1121937 89325 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_47 : entry false policyP692k19h19 19 19 77940 75687 5 1119911 89325 129862 = true := by
  decide +kernel

private theorem partP692k19h19_48 : entry false policyP692k19h19 19 19 75687 74266 5 1103653 89325 129862 = true := by
  decide +kernel

private theorem partP692k19h19_49 : entry false policyP692k19h19 19 19 74266 73291 5 1093273 89325 129862 = true := by
  decide +kernel

private theorem partP692k19h19_50 : entry false policyP692k19h19 19 19 73291 72745 5 1086095 89325 129862 = true := by
  decide +kernel

private theorem partP692k19h19_51 : entry false policyP692k19h19 19 19 72745 72390 5 1082053 89325 129862 = true := by
  decide +kernel

private theorem partP692k19h19_53 : entry false policyP692k19h19 19 19 72390 70718 5 1079417 89325 109593 = true := by
  decide +kernel

private theorem partP692k19h19_54 : entry false policyP692k19h19 19 19 70718 69660 5 1066917 89325 109593 = true := by
  decide +kernel

private theorem partP692k19h19_55 : entry false policyP692k19h19 19 19 69660 68964 5 1058929 89325 109593 = true := by
  decide +kernel

private theorem partP692k19h19_56 : entry false policyP692k19h19 19 19 68964 68235 4 1053640 89325 109593 = true := by
  decide +kernel

private theorem partP692k19h19_57 : entry false policyP692k19h19 19 19 68235 67096 4 1048074 89325 109593 = true := by
  decide +kernel

private theorem partP692k19h19_58 : entry false policyP692k19h19 19 19 67096 65345 4 1039316 89325 109593 = true := by
  decide +kernel

private theorem partP692k19h19_59 : entry false policyP692k19h19 19 19 65345 62586 4 1025708 89325 109593 = true := by
  decide +kernel

private theorem partP692k19h19_60 : entry false policyP692k19h19 19 19 62586 58231 4 1003888 89325 109593 = true := by
  decide +kernel

private theorem partP692k19h19_61 : entry false policyP692k19h19 19 19 58231 51258 4 968446 89325 109593 = true := by
  decide +kernel

private theorem partP692k19h19_62 : entry false policyP692k19h19 19 19 51258 39645 4 908810 89325 109593 = true := by
  decide +kernel

private theorem chainP692k19h19_63 : ChainAt false policyP692k19h19 19 19 39645 89325 109593 :=
  ChainAt.close (by decide +kernel : min 109593 (Maple.exteriorCost 39645) < 89325)

private theorem chainP692k19h19_55 : ChainAt false policyP692k19h19 19 19 69660 89325 109593 :=
  ChainAt.cons partP692k19h19_55 (ChainAt.cons partP692k19h19_56 (ChainAt.cons partP692k19h19_57 (ChainAt.cons partP692k19h19_58 (ChainAt.cons partP692k19h19_59 (ChainAt.cons partP692k19h19_60 (ChainAt.cons partP692k19h19_61 (ChainAt.cons partP692k19h19_62 (chainP692k19h19_63))))))))

private theorem partP692k19h19_64 : entry false policyP692k19h19 19 19 72390 70936 5 1079417 109593 129862 = true := by
  decide +kernel

private theorem partP692k19h19_65 : entry false policyP692k19h19 19 19 70936 69846 5 1068555 109593 129862 = true := by
  decide +kernel

private theorem partP692k19h19_66 : entry false policyP692k19h19 19 19 69846 69136 5 1060337 109593 129862 = true := by
  decide +kernel

private theorem partP692k19h19_67 : entry false policyP692k19h19 19 19 69136 68427 5 1054951 109593 129862 = true := by
  decide +kernel

private theorem partP692k19h19_68 : entry false policyP692k19h19 19 19 68427 67713 4 1049544 109593 129862 = true := by
  decide +kernel

private theorem partP692k19h19_69 : entry false policyP692k19h19 19 19 67713 66636 4 1044070 109593 129862 = true := by
  decide +kernel

private theorem partP692k19h19_70 : entry false policyP692k19h19 19 19 66636 64895 4 1035758 109593 129862 = true := by
  decide +kernel

private theorem partP692k19h19_71 : entry false policyP692k19h19 19 19 64895 62131 4 1022180 109593 129862 = true := by
  decide +kernel

private theorem partP692k19h19_72 : entry false policyP692k19h19 19 19 62131 57663 4 1000244 109593 129862 = true := by
  decide +kernel

private theorem partP692k19h19_73 : entry false policyP692k19h19 19 19 57663 49573 4 963726 109593 129862 = true := by
  decide +kernel

private theorem chainP692k19h19_74 : ChainAt false policyP692k19h19 19 19 49573 109593 129862 :=
  ChainAt.close (by decide +kernel : min 129862 (Maple.exteriorCost 49573) < 109593)

private theorem chainP692k19h19_66 : ChainAt false policyP692k19h19 19 19 69846 109593 129862 :=
  ChainAt.cons partP692k19h19_66 (ChainAt.cons partP692k19h19_67 (ChainAt.cons partP692k19h19_68 (ChainAt.cons partP692k19h19_69 (ChainAt.cons partP692k19h19_70 (ChainAt.cons partP692k19h19_71 (ChainAt.cons partP692k19h19_72 (ChainAt.cons partP692k19h19_73 (chainP692k19h19_74))))))))

private theorem chainP692k19h19_52 : ChainAt false policyP692k19h19 19 19 72390 89325 129862 :=
  ChainAt.split (mid:=109593) (ChainAt.cons partP692k19h19_53 (ChainAt.cons partP692k19h19_54 (chainP692k19h19_55))) (ChainAt.cons partP692k19h19_64 (ChainAt.cons partP692k19h19_65 (chainP692k19h19_66)))

private theorem partP692k19h19_75 : entry false policyP692k19h19 19 19 77940 75915 5 1119911 129862 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_76 : entry false policyP692k19h19 19 19 75915 74047 5 1105309 129862 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_77 : entry false policyP692k19h19 19 19 74047 72329 5 1091665 129862 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_78 : entry false policyP692k19h19 19 19 72329 70833 5 1078965 129862 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_79 : entry false policyP692k19h19 19 19 70833 69312 5 1067781 129862 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_80 : entry false policyP692k19h19 19 19 69312 67691 5 1056289 129862 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_81 : entry false policyP692k19h19 19 19 67691 66051 4 1043900 129862 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_82 : entry false policyP692k19h19 19 19 66051 62937 4 1031216 129862 1000000 = true := by
  decide +kernel

private theorem partP692k19h19_83 : entry false policyP692k19h19 19 19 62937 56950 5 1006690 129862 1000000 = true := by
  decide +kernel

private theorem chainP692k19h19_84 : ChainAt false policyP692k19h19 19 19 56950 129862 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 56950) < 129862)

private theorem chainP692k19h19_83 : ChainAt false policyP692k19h19 19 19 62937 129862 1000000 :=
  ChainAt.cons partP692k19h19_83 (chainP692k19h19_84)

private theorem chainP692k19h19_46 : ChainAt false policyP692k19h19 19 19 77940 89325 1000000 :=
  ChainAt.split (mid:=129862) (ChainAt.cons partP692k19h19_47 (ChainAt.cons partP692k19h19_48 (ChainAt.cons partP692k19h19_49 (ChainAt.cons partP692k19h19_50 (ChainAt.cons partP692k19h19_51 (chainP692k19h19_52)))))) (ChainAt.cons partP692k19h19_75 (ChainAt.cons partP692k19h19_76 (ChainAt.cons partP692k19h19_77 (ChainAt.cons partP692k19h19_78 (ChainAt.cons partP692k19h19_79 (ChainAt.cons partP692k19h19_80 (ChainAt.cons partP692k19h19_81 (ChainAt.cons partP692k19h19_82 (chainP692k19h19_83)))))))))

private theorem chainP692k19h19_41 : ChainAt false policyP692k19h19 19 19 81346 89325 1000000 :=
  ChainAt.cons partP692k19h19_41 (ChainAt.cons partP692k19h19_42 (ChainAt.cons partP692k19h19_43 (ChainAt.cons partP692k19h19_44 (ChainAt.cons partP692k19h19_45 (chainP692k19h19_46)))))

private theorem chainP692k19h19_12 : ChainAt false policyP692k19h19 19 19 81346 0 1000000 :=
  ChainAt.split (mid:=89325) (chainP692k19h19_13) (chainP692k19h19_41)

private theorem coverP692k19h19 : Covers false policyP692k19h19 19 19 :=
  ChainAt.cons partP692k19h19_0 (ChainAt.cons partP692k19h19_1 (ChainAt.cons partP692k19h19_2 (ChainAt.cons partP692k19h19_3 (ChainAt.cons partP692k19h19_4 (ChainAt.cons partP692k19h19_5 (ChainAt.cons partP692k19h19_6 (ChainAt.cons partP692k19h19_7 (ChainAt.cons partP692k19h19_8 (ChainAt.cons partP692k19h19_9 (ChainAt.cons partP692k19h19_10 (ChainAt.cons partP692k19h19_11 (chainP692k19h19_12))))))))))))

theorem rangeP692k19h19 : Section false 692 693 19 19 :=
  section_of (p:=9536) (u:=99166) (P:=41698) coverP692k19h19 tollP692k19h19 gainP692k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
