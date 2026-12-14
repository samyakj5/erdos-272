module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 597 to 603, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP597k18h18 : Mid.Policy := ⟨597, 603, 8, 5, 10047, 99122, false⟩

private theorem gainP597k18h18 : WorstPoint.Gram.checkGain false 18 36851 597 7 = true := by
  decide +kernel

private theorem tollP597k18h18 : WorstPoint.crestToll policyP597k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP597k18h18_0 : entry false policyP597k18h18 18 18 254000 166101 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_1 : entry false policyP597k18h18 18 18 166101 143166 4 1633731 0 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_2 : entry false policyP597k18h18 18 18 143166 131998 4 1517003 0 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_3 : entry false policyP597k18h18 18 18 131998 126254 4 1456773 0 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_4 : entry false policyP597k18h18 18 18 126254 123439 4 1424801 0 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_5 : entry false policyP597k18h18 18 18 123439 116874 4 1408867 0 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_6 : entry false policyP597k18h18 18 18 116874 111649 4 1370985 0 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_7 : entry false policyP597k18h18 18 18 111649 108063 4 1340069 0 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_8 : entry false policyP597k18h18 18 18 108063 105908 4 1318429 0 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_9 : entry false policyP597k18h18 18 18 105908 104547 4 1305253 0 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_10 : entry false policyP597k18h18 18 18 104547 103532 4 1296861 0 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_11 : entry false policyP597k18h18 18 18 103532 102896 4 1290567 0 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_12 : entry false policyP597k18h18 18 18 102896 102536 4 1286609 0 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_14 : entry false policyP597k18h18 18 18 102536 96483 5 1284361 0 115990 = true := by
  decide +kernel

private theorem partP597k18h18_15 : entry false policyP597k18h18 18 18 96483 92874 5 1245981 0 115990 = true := by
  decide +kernel

private theorem partP597k18h18_16 : entry false policyP597k18h18 18 18 92874 90670 5 1222521 0 115990 = true := by
  decide +kernel

private theorem partP597k18h18_17 : entry false policyP597k18h18 18 18 90670 89458 5 1207971 0 115990 = true := by
  decide +kernel

private theorem partP597k18h18_18 : entry false policyP597k18h18 18 18 89458 88620 5 1199893 0 115990 = true := by
  decide +kernel

private theorem partP597k18h18_19 : entry false policyP597k18h18 18 18 88620 88100 5 1194277 0 115990 = true := by
  decide +kernel

private theorem partP597k18h18_20 : entry false policyP597k18h18 18 18 88100 87804 5 1190777 0 115990 = true := by
  decide +kernel

private theorem partP597k18h18_22 : entry false policyP597k18h18 18 18 87804 84194 5 1188781 0 57995 = true := by
  decide +kernel

private theorem partP597k18h18_23 : entry false policyP597k18h18 18 18 84194 81977 5 1164161 0 57995 = true := by
  decide +kernel

private theorem partP597k18h18_24 : entry false policyP597k18h18 18 18 81977 80556 5 1148777 0 57995 = true := by
  decide +kernel

private theorem partP597k18h18_25 : entry false policyP597k18h18 18 18 80556 79714 5 1138807 0 57995 = true := by
  decide +kernel

private theorem partP597k18h18_26 : entry false policyP597k18h18 18 18 79714 79233 5 1132859 0 57995 = true := by
  decide +kernel

private theorem partP597k18h18_27 : entry false policyP597k18h18 18 18 79233 78957 5 1129447 0 57995 = true := by
  decide +kernel

private theorem partP597k18h18_29 : entry false policyP597k18h18 18 18 78957 72472 4 747269874750 0 28997 = true := by
  decide +kernel

private theorem partP597k18h18_30 : entry false policyP597k18h18 18 18 72472 63534 4 774491854826 0 28997 = true := by
  decide +kernel

private theorem partP597k18h18_31 : entry false policyP597k18h18 18 18 63534 51303 4 812665824414 0 28997 = true := by
  decide +kernel

private theorem partP597k18h18_32 : entry false policyP597k18h18 18 18 51303 34241 4 866215775732 0 28997 = true := by
  decide +kernel

private theorem partP597k18h18_33 : entry false policyP597k18h18 18 18 34241 9971 4 743684 0 28997 = true := by
  decide +kernel

private theorem partP597k18h18_34 : entry false policyP597k18h18 18 18 9971 0 2 402930 0 28997 = true := by
  decide +kernel

private theorem partP597k18h18_35 : entry false policyP597k18h18 18 18 78957 75603 4 637139715844 28997 57995 = true := by
  decide +kernel

private theorem partP597k18h18_36 : entry false policyP597k18h18 18 18 75603 71103 4 650933702910 28997 57995 = true := by
  decide +kernel

private theorem partP597k18h18_37 : entry false policyP597k18h18 18 18 71103 65060 4 669595684532 28997 57995 = true := by
  decide +kernel

private theorem partP597k18h18_38 : entry false policyP597k18h18 18 18 65060 56950 4 694945657752 28997 57995 = true := by
  decide +kernel

private theorem partP597k18h18_39 : entry false policyP597k18h18 18 18 56950 46075 4 729507617200 28997 57995 = true := by
  decide +kernel

private theorem partP597k18h18_40 : entry false policyP597k18h18 18 18 46075 31157 4 776889551546 28997 57995 = true := by
  decide +kernel

private theorem partP597k18h18_41 : entry false policyP597k18h18 18 18 31157 6682 4 581024 28997 57995 = true := by
  decide +kernel

private theorem chainP597k18h18_42 : ChainAt false policyP597k18h18 18 18 6682 28997 57995 :=
  ChainAt.close (by decide +kernel : min 57995 (Maple.exteriorCost 6682) < 28997)

private theorem chainP597k18h18_28 : ChainAt false policyP597k18h18 18 18 78957 0 57995 :=
  ChainAt.split (mid:=28997) (ChainAt.cons partP597k18h18_29 (ChainAt.cons partP597k18h18_30 (ChainAt.cons partP597k18h18_31 (ChainAt.cons partP597k18h18_32 (ChainAt.cons partP597k18h18_33 (ChainAt.endAt partP597k18h18_34)))))) (ChainAt.cons partP597k18h18_35 (ChainAt.cons partP597k18h18_36 (ChainAt.cons partP597k18h18_37 (ChainAt.cons partP597k18h18_38 (ChainAt.cons partP597k18h18_39 (ChainAt.cons partP597k18h18_40 (ChainAt.cons partP597k18h18_41 (chainP597k18h18_42))))))))

private theorem chainP597k18h18_27 : ChainAt false policyP597k18h18 18 18 79233 0 57995 :=
  ChainAt.cons partP597k18h18_27 (chainP597k18h18_28)

private theorem partP597k18h18_43 : entry false policyP597k18h18 18 18 87804 84951 5 1096415 57995 115990 = true := by
  decide +kernel

private theorem partP597k18h18_44 : entry false policyP597k18h18 18 18 84951 83176 5 1072765 57995 115990 = true := by
  decide +kernel

private theorem partP597k18h18_45 : entry false policyP597k18h18 18 18 83176 81996 5 1057751 57995 115990 = true := by
  decide +kernel

private theorem partP597k18h18_46 : entry false policyP597k18h18 18 18 81996 81036 5 1047635 57995 115990 = true := by
  decide +kernel

private theorem partP597k18h18_47 : entry false policyP597k18h18 18 18 81036 80417 5 1039323 57995 115990 = true := by
  decide +kernel

private theorem partP597k18h18_48 : entry false policyP597k18h18 18 18 80417 79980 5 1033923 57995 115990 = true := by
  decide +kernel

private theorem partP597k18h18_49 : entry false policyP597k18h18 18 18 79980 79701 5 1030091 57995 115990 = true := by
  decide +kernel

private theorem partP597k18h18_51 : entry false policyP597k18h18 18 18 79701 77697 5 1027637 57995 86992 = true := by
  decide +kernel

private theorem partP597k18h18_52 : entry false policyP597k18h18 18 18 77697 76385 5 1009809 57995 86992 = true := by
  decide +kernel

private theorem partP597k18h18_53 : entry false policyP597k18h18 18 18 76385 75465 4 538889536828 57995 86992 = true := by
  decide +kernel

private theorem partP597k18h18_54 : entry false policyP597k18h18 18 18 75465 74258 4 542623532142 57995 86992 = true := by
  decide +kernel

private theorem partP597k18h18_55 : entry false policyP597k18h18 18 18 74258 72632 4 547533525882 57995 86992 = true := by
  decide +kernel

private theorem partP597k18h18_56 : entry false policyP597k18h18 18 18 72632 70472 4 554165517232 57995 86992 = true := by
  decide +kernel

private theorem partP597k18h18_57 : entry false policyP597k18h18 18 18 70472 67646 4 563011505338 57995 86992 = true := by
  decide +kernel

private theorem partP597k18h18_58 : entry false policyP597k18h18 18 18 67646 63854 4 574645489022 57995 86992 = true := by
  decide +kernel

private theorem partP597k18h18_59 : entry false policyP597k18h18 18 18 63854 58777 4 590367465616 57995 86992 = true := by
  decide +kernel

private theorem partP597k18h18_60 : entry false policyP597k18h18 18 18 58777 51927 4 611621431068 57995 86992 = true := by
  decide +kernel

private theorem partP597k18h18_61 : entry false policyP597k18h18 18 18 51927 42641 4 736206 57995 86992 = true := by
  decide +kernel

private theorem partP597k18h18_62 : entry false policyP597k18h18 18 18 42641 26982 4 600904 57995 86992 = true := by
  decide +kernel

private theorem chainP597k18h18_63 : ChainAt false policyP597k18h18 18 18 26982 57995 86992 :=
  ChainAt.close (by decide +kernel : min 86992 (Maple.exteriorCost 26982) < 57995)

private theorem chainP597k18h18_62 : ChainAt false policyP597k18h18 18 18 42641 57995 86992 :=
  ChainAt.cons partP597k18h18_62 (chainP597k18h18_63)

private theorem partP597k18h18_64 : entry false policyP597k18h18 18 18 79701 77240 5 958233 86992 115990 = true := by
  decide +kernel

private theorem partP597k18h18_65 : entry false policyP597k18h18 18 18 77240 75488 5 932595 86992 115990 = true := by
  decide +kernel

private theorem partP597k18h18_66 : entry false policyP597k18h18 18 18 75488 74297 5 913799 86992 115990 = true := by
  decide +kernel

private theorem partP597k18h18_67 : entry false policyP597k18h18 18 18 74297 73174 5 900743 86992 115990 = true := by
  decide +kernel

private theorem partP597k18h18_68 : entry false policyP597k18h18 18 18 73174 72417 5 888213 86992 115990 = true := by
  decide +kernel

private theorem partP597k18h18_69 : entry false policyP597k18h18 18 18 72417 71865 5 879641 86992 115990 = true := by
  decide +kernel

private theorem partP597k18h18_70 : entry false policyP597k18h18 18 18 71865 71474 5 873323 86992 115990 = true := by
  decide +kernel

private theorem partP597k18h18_71 : entry false policyP597k18h18 18 18 71474 71209 5 868813 86992 115990 = true := by
  decide +kernel

private theorem partP597k18h18_73 : entry false policyP597k18h18 18 18 71209 67566 4 452281318018 86992 101491 = true := by
  decide +kernel

private theorem partP597k18h18_74 : entry false policyP597k18h18 18 18 67566 62537 4 467037289038 86992 101491 = true := by
  decide +kernel

private theorem partP597k18h18_75 : entry false policyP597k18h18 18 18 62537 55502 4 487593243816 86992 101491 = true := by
  decide +kernel

private theorem partP597k18h18_76 : entry false policyP597k18h18 18 18 55502 45422 4 516715165766 86992 101491 = true := by
  decide +kernel

private theorem partP597k18h18_77 : entry false policyP597k18h18 18 18 45422 27165 5 516852941504 86992 101491 = true := by
  decide +kernel

private theorem chainP597k18h18_78 : ChainAt false policyP597k18h18 18 18 27165 86992 101491 :=
  ChainAt.close (by decide +kernel : min 101491 (Maple.exteriorCost 27165) < 86992)

private theorem chainP597k18h18_75 : ChainAt false policyP597k18h18 18 18 62537 86992 101491 :=
  ChainAt.cons partP597k18h18_75 (ChainAt.cons partP597k18h18_76 (ChainAt.cons partP597k18h18_77 (chainP597k18h18_78)))

private theorem partP597k18h18_79 : entry false policyP597k18h18 18 18 71209 68683 4 398951212582 101491 115990 = true := by
  decide +kernel

private theorem partP597k18h18_80 : entry false policyP597k18h18 18 18 68683 65137 4 409097188478 101491 115990 = true := by
  decide +kernel

private theorem partP597k18h18_81 : entry false policyP597k18h18 18 18 65137 60110 4 423425150940 101491 115990 = true := by
  decide +kernel

private theorem partP597k18h18_82 : entry false policyP597k18h18 18 18 60110 52630 5 403171046738 101491 115990 = true := by
  decide +kernel

private theorem partP597k18h18_83 : entry false policyP597k18h18 18 18 52630 38759 5 433426907040 101491 115990 = true := by
  decide +kernel

private theorem chainP597k18h18_84 : ChainAt false policyP597k18h18 18 18 38759 101491 115990 :=
  ChainAt.close (by decide +kernel : min 115990 (Maple.exteriorCost 38759) < 101491)

private theorem chainP597k18h18_81 : ChainAt false policyP597k18h18 18 18 65137 101491 115990 :=
  ChainAt.cons partP597k18h18_81 (ChainAt.cons partP597k18h18_82 (ChainAt.cons partP597k18h18_83 (chainP597k18h18_84)))

private theorem chainP597k18h18_72 : ChainAt false policyP597k18h18 18 18 71209 86992 115990 :=
  ChainAt.split (mid:=101491) (ChainAt.cons partP597k18h18_73 (ChainAt.cons partP597k18h18_74 (chainP597k18h18_75))) (ChainAt.cons partP597k18h18_79 (ChainAt.cons partP597k18h18_80 (chainP597k18h18_81)))

private theorem chainP597k18h18_50 : ChainAt false policyP597k18h18 18 18 79701 57995 115990 :=
  ChainAt.split (mid:=86992) (ChainAt.cons partP597k18h18_51 (ChainAt.cons partP597k18h18_52 (ChainAt.cons partP597k18h18_53 (ChainAt.cons partP597k18h18_54 (ChainAt.cons partP597k18h18_55 (ChainAt.cons partP597k18h18_56 (ChainAt.cons partP597k18h18_57 (ChainAt.cons partP597k18h18_58 (ChainAt.cons partP597k18h18_59 (ChainAt.cons partP597k18h18_60 (ChainAt.cons partP597k18h18_61 (chainP597k18h18_62)))))))))))) (ChainAt.cons partP597k18h18_64 (ChainAt.cons partP597k18h18_65 (ChainAt.cons partP597k18h18_66 (ChainAt.cons partP597k18h18_67 (ChainAt.cons partP597k18h18_68 (ChainAt.cons partP597k18h18_69 (ChainAt.cons partP597k18h18_70 (ChainAt.cons partP597k18h18_71 (chainP597k18h18_72)))))))))

private theorem chainP597k18h18_48 : ChainAt false policyP597k18h18 18 18 80417 57995 115990 :=
  ChainAt.cons partP597k18h18_48 (ChainAt.cons partP597k18h18_49 (chainP597k18h18_50))

private theorem chainP597k18h18_21 : ChainAt false policyP597k18h18 18 18 87804 0 115990 :=
  ChainAt.split (mid:=57995) (ChainAt.cons partP597k18h18_22 (ChainAt.cons partP597k18h18_23 (ChainAt.cons partP597k18h18_24 (ChainAt.cons partP597k18h18_25 (ChainAt.cons partP597k18h18_26 (chainP597k18h18_27)))))) (ChainAt.cons partP597k18h18_43 (ChainAt.cons partP597k18h18_44 (ChainAt.cons partP597k18h18_45 (ChainAt.cons partP597k18h18_46 (ChainAt.cons partP597k18h18_47 (chainP597k18h18_48))))))

private theorem partP597k18h18_85 : entry false policyP597k18h18 18 18 102536 97688 5 1110975 115990 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_86 : entry false policyP597k18h18 18 18 97688 93738 5 1065493 115990 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_87 : entry false policyP597k18h18 18 18 93738 90242 5 1026505 115990 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_88 : entry false policyP597k18h18 18 18 90242 87065 5 990321 115990 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_89 : entry false policyP597k18h18 18 18 87065 84277 5 955863 115990 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_90 : entry false policyP597k18h18 18 18 84277 81898 5 924205 115990 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_91 : entry false policyP597k18h18 18 18 81898 79536 5 895993 115990 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_92 : entry false policyP597k18h18 18 18 79536 77363 5 866737 115990 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_93 : entry false policyP597k18h18 18 18 77363 75312 5 838569 115990 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_94 : entry false policyP597k18h18 18 18 75312 73219 5 810719 115990 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_95 : entry false policyP597k18h18 18 18 73219 71135 5 780835 115990 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_96 : entry false policyP597k18h18 18 18 71135 69055 5 749355 115990 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_97 : entry false policyP597k18h18 18 18 69055 66790 5 715883 115990 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_98 : entry false policyP597k18h18 18 18 66790 64316 5 676553 115990 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_99 : entry false policyP597k18h18 18 18 64316 60608 5 629128 115990 1000000 = true := by
  decide +kernel

private theorem partP597k18h18_100 : entry false policyP597k18h18 18 18 60608 52223 5 348162892882 115990 1000000 = true := by
  decide +kernel

private theorem chainP597k18h18_101 : ChainAt false policyP597k18h18 18 18 52223 115990 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 52223) < 115990)

private theorem chainP597k18h18_98 : ChainAt false policyP597k18h18 18 18 66790 115990 1000000 :=
  ChainAt.cons partP597k18h18_98 (ChainAt.cons partP597k18h18_99 (ChainAt.cons partP597k18h18_100 (chainP597k18h18_101)))

private theorem chainP597k18h18_13 : ChainAt false policyP597k18h18 18 18 102536 0 1000000 :=
  ChainAt.split (mid:=115990) (ChainAt.cons partP597k18h18_14 (ChainAt.cons partP597k18h18_15 (ChainAt.cons partP597k18h18_16 (ChainAt.cons partP597k18h18_17 (ChainAt.cons partP597k18h18_18 (ChainAt.cons partP597k18h18_19 (ChainAt.cons partP597k18h18_20 (chainP597k18h18_21)))))))) (ChainAt.cons partP597k18h18_85 (ChainAt.cons partP597k18h18_86 (ChainAt.cons partP597k18h18_87 (ChainAt.cons partP597k18h18_88 (ChainAt.cons partP597k18h18_89 (ChainAt.cons partP597k18h18_90 (ChainAt.cons partP597k18h18_91 (ChainAt.cons partP597k18h18_92 (ChainAt.cons partP597k18h18_93 (ChainAt.cons partP597k18h18_94 (ChainAt.cons partP597k18h18_95 (ChainAt.cons partP597k18h18_96 (ChainAt.cons partP597k18h18_97 (chainP597k18h18_98))))))))))))))

private theorem coverP597k18h18 : Covers false policyP597k18h18 18 18 :=
  ChainAt.cons partP597k18h18_0 (ChainAt.cons partP597k18h18_1 (ChainAt.cons partP597k18h18_2 (ChainAt.cons partP597k18h18_3 (ChainAt.cons partP597k18h18_4 (ChainAt.cons partP597k18h18_5 (ChainAt.cons partP597k18h18_6 (ChainAt.cons partP597k18h18_7 (ChainAt.cons partP597k18h18_8 (ChainAt.cons partP597k18h18_9 (ChainAt.cons partP597k18h18_10 (ChainAt.cons partP597k18h18_11 (ChainAt.cons partP597k18h18_12 (chainP597k18h18_13)))))))))))))

theorem rangeP597k18h18 : Section false 597 603 18 18 :=
  section_of (p:=10047) (u:=99122) (P:=36851) coverP597k18h18 tollP597k18h18 gainP597k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
