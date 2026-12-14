module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 583 to 586, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP583k17h17 : Mid.Policy := ⟨583, 586, 8, 5, 9962, 98957, false⟩

private theorem gainP583k17h17 : WorstPoint.Gram.checkGain false 17 35573 583 4 = true := by
  decide +kernel

private theorem tollP583k17h17 : WorstPoint.crestToll policyP583k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP583k17h17_0 : entry false policyP583k17h17 17 17 254000 162879 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_1 : entry false policyP583k17h17 17 17 162879 139130 4 1617843 0 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_2 : entry false policyP583k17h17 17 17 139130 126413 4 1495517 0 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_3 : entry false policyP583k17h17 17 17 126413 119683 4 1425697 0 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_4 : entry false policyP583k17h17 17 17 119683 109798 4 1387321 0 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_5 : entry false policyP583k17h17 17 17 109798 102237 4 1328943 0 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_6 : entry false policyP583k17h17 17 17 102237 97282 4 1282493 0 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_7 : entry false policyP583k17h17 17 17 97282 94046 4 1251115 0 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_8 : entry false policyP583k17h17 17 17 94046 91855 4 1230189 0 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_9 : entry false policyP583k17h17 17 17 91855 90372 4 1215815 0 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_10 : entry false policyP583k17h17 17 17 90372 89512 4 1205989 0 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_11 : entry false policyP583k17h17 17 17 89512 88939 4 1200255 0 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_12 : entry false policyP583k17h17 17 17 88939 88616 4 1196417 0 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_14 : entry false policyP583k17h17 17 17 88616 83165 4 1194249 0 98274 = true := by
  decide +kernel

private theorem partP583k17h17_15 : entry false policyP583k17h17 17 17 83165 80119 4 1157045 0 98274 = true := by
  decide +kernel

private theorem partP583k17h17_16 : entry false policyP583k17h17 17 17 80119 78627 4 1135723 0 98274 = true := by
  decide +kernel

private theorem partP583k17h17_17 : entry false policyP583k17h17 17 17 78627 77869 4 1125133 0 98274 = true := by
  decide +kernel

private theorem partP583k17h17_18 : entry false policyP583k17h17 17 17 77869 77460 4 1119713 0 98274 = true := by
  decide +kernel

private theorem partP583k17h17_20 : entry false policyP583k17h17 17 17 77460 74562 4 1116777 0 49137 = true := by
  decide +kernel

private theorem partP583k17h17_21 : entry false policyP583k17h17 17 17 74562 73039 4 1095753 0 49137 = true := by
  decide +kernel

private theorem partP583k17h17_22 : entry false policyP583k17h17 17 17 73039 72236 4 1084541 0 49137 = true := by
  decide +kernel

private theorem partP583k17h17_23 : entry false policyP583k17h17 17 17 72236 71832 4 1078583 0 49137 = true := by
  decide +kernel

private theorem partP583k17h17_25 : entry false policyP583k17h17 17 17 71832 70110 4 1075571 0 24568 = true := by
  decide +kernel

private theorem partP583k17h17_26 : entry false policyP583k17h17 17 17 70110 69214 4 1062643 0 24568 = true := by
  decide +kernel

private theorem partP583k17h17_27 : entry false policyP583k17h17 17 17 69214 68158 4 789765845618 0 24568 = true := by
  decide +kernel

private theorem partP583k17h17_28 : entry false policyP583k17h17 17 17 68158 66575 4 794271842064 0 24568 = true := by
  decide +kernel

private theorem partP583k17h17_29 : entry false policyP583k17h17 17 17 66575 64160 4 801047836642 0 24568 = true := by
  decide +kernel

private theorem partP583k17h17_30 : entry false policyP583k17h17 17 17 64160 60652 4 811431828134 0 24568 = true := by
  decide +kernel

private theorem partP583k17h17_31 : entry false policyP583k17h17 17 17 60652 55312 4 826621815236 0 24568 = true := by
  decide +kernel

private theorem partP583k17h17_32 : entry false policyP583k17h17 17 17 55312 47266 4 849985794236 0 24568 = true := by
  decide +kernel

private theorem partP583k17h17_33 : entry false policyP583k17h17 17 17 47266 34991 4 885769758908 0 24568 = true := by
  decide +kernel

private theorem partP583k17h17_34 : entry false policyP583k17h17 17 17 34991 15968 4 941791693536 0 24568 = true := by
  decide +kernel

private theorem partP583k17h17_35 : entry false policyP583k17h17 17 17 15968 0 2 508970 0 24568 = true := by
  decide +kernel

private theorem chainP583k17h17_27 : ChainAt false policyP583k17h17 17 17 69214 0 24568 :=
  ChainAt.cons partP583k17h17_27 (ChainAt.cons partP583k17h17_28 (ChainAt.cons partP583k17h17_29 (ChainAt.cons partP583k17h17_30 (ChainAt.cons partP583k17h17_31 (ChainAt.cons partP583k17h17_32 (ChainAt.cons partP583k17h17_33 (ChainAt.cons partP583k17h17_34 (ChainAt.endAt partP583k17h17_35))))))))

private theorem partP583k17h17_36 : entry false policyP583k17h17 17 17 71832 70607 4 1029983 24568 49137 = true := by
  decide +kernel

private theorem partP583k17h17_37 : entry false policyP583k17h17 17 17 70607 69928 4 1019903 24568 49137 = true := by
  decide +kernel

private theorem partP583k17h17_38 : entry false policyP583k17h17 17 17 69928 69568 4 1014271 24568 49137 = true := by
  decide +kernel

private theorem partP583k17h17_40 : entry false policyP583k17h17 17 17 69568 67572 4 694251705520 24568 36852 = true := by
  decide +kernel

private theorem partP583k17h17_41 : entry false policyP583k17h17 17 17 67572 64567 4 702643697108 24568 36852 = true := by
  decide +kernel

private theorem partP583k17h17_42 : entry false policyP583k17h17 17 17 64567 60056 4 715347683930 24568 36852 = true := by
  decide +kernel

private theorem partP583k17h17_43 : entry false policyP583k17h17 17 17 60056 53209 4 734583662880 24568 36852 = true := by
  decide +kernel

private theorem partP583k17h17_44 : entry false policyP583k17h17 17 17 53209 42776 4 764163627496 24568 36852 = true := by
  decide +kernel

private theorem partP583k17h17_45 : entry false policyP583k17h17 17 17 42776 26433 4 810173563024 24568 36852 = true := by
  decide +kernel

private theorem partP583k17h17_46 : entry false policyP583k17h17 17 17 26433 0 4 530976 24568 36852 = true := by
  decide +kernel

private theorem partP583k17h17_47 : entry false policyP583k17h17 17 17 69568 68557 4 647669632464 36852 49137 = true := by
  decide +kernel

private theorem partP583k17h17_48 : entry false policyP583k17h17 17 17 68557 67045 4 651885627724 36852 49137 = true := by
  decide +kernel

private theorem partP583k17h17_49 : entry false policyP583k17h17 17 17 67045 64770 4 658207620484 36852 49137 = true := by
  decide +kernel

private theorem partP583k17h17_50 : entry false policyP583k17h17 17 17 64770 61368 4 667759609228 36852 49137 = true := by
  decide +kernel

private theorem partP583k17h17_51 : entry false policyP583k17h17 17 17 61368 56164 4 682131591514 36852 49137 = true := by
  decide +kernel

private theorem partP583k17h17_52 : entry false policyP583k17h17 17 17 56164 48269 4 704333562086 36852 49137 = true := by
  decide +kernel

private theorem partP583k17h17_53 : entry false policyP583k17h17 17 17 48269 36091 4 738531510670 36852 49137 = true := by
  decide +kernel

private theorem partP583k17h17_54 : entry false policyP583k17h17 17 17 36091 16643 4 792569406506 36852 49137 = true := by
  decide +kernel

private theorem chainP583k17h17_55 : ChainAt false policyP583k17h17 17 17 16643 36852 49137 :=
  ChainAt.close (by decide +kernel : min 49137 (Maple.exteriorCost 16643) < 36852)

private theorem chainP583k17h17_39 : ChainAt false policyP583k17h17 17 17 69568 24568 49137 :=
  ChainAt.split (mid:=36852) (ChainAt.cons partP583k17h17_40 (ChainAt.cons partP583k17h17_41 (ChainAt.cons partP583k17h17_42 (ChainAt.cons partP583k17h17_43 (ChainAt.cons partP583k17h17_44 (ChainAt.cons partP583k17h17_45 (ChainAt.endAt partP583k17h17_46))))))) (ChainAt.cons partP583k17h17_47 (ChainAt.cons partP583k17h17_48 (ChainAt.cons partP583k17h17_49 (ChainAt.cons partP583k17h17_50 (ChainAt.cons partP583k17h17_51 (ChainAt.cons partP583k17h17_52 (ChainAt.cons partP583k17h17_53 (ChainAt.cons partP583k17h17_54 (chainP583k17h17_55)))))))))

private theorem chainP583k17h17_38 : ChainAt false policyP583k17h17 17 17 69928 24568 49137 :=
  ChainAt.cons partP583k17h17_38 (chainP583k17h17_39)

private theorem chainP583k17h17_24 : ChainAt false policyP583k17h17 17 17 71832 0 49137 :=
  ChainAt.split (mid:=24568) (ChainAt.cons partP583k17h17_25 (ChainAt.cons partP583k17h17_26 (chainP583k17h17_27))) (ChainAt.cons partP583k17h17_36 (ChainAt.cons partP583k17h17_37 (chainP583k17h17_38)))

private theorem partP583k17h17_56 : entry false policyP583k17h17 17 17 77460 75294 4 1026947 49137 98274 = true := by
  decide +kernel

private theorem partP583k17h17_57 : entry false policyP583k17h17 17 17 75294 74184 4 1008023 49137 98274 = true := by
  decide +kernel

private theorem partP583k17h17_58 : entry false policyP583k17h17 17 17 74184 73538 4 998171 49137 98274 = true := by
  decide +kernel

private theorem partP583k17h17_59 : entry false policyP583k17h17 17 17 73538 73199 4 992387 49137 98274 = true := by
  decide +kernel

private theorem partP583k17h17_61 : entry false policyP583k17h17 17 17 73199 71546 4 989337 49137 73705 = true := by
  decide +kernel

private theorem partP583k17h17_62 : entry false policyP583k17h17 17 17 71546 70645 4 974309 49137 73705 = true := by
  decide +kernel

private theorem partP583k17h17_63 : entry false policyP583k17h17 17 17 70645 70145 4 966009 49137 73705 = true := by
  decide +kernel

private theorem partP583k17h17_64 : entry false policyP583k17h17 17 17 70145 69892 4 961369 49137 73705 = true := by
  decide +kernel

private theorem partP583k17h17_66 : entry false policyP583k17h17 17 17 69892 68869 4 959011 49137 61421 = true := by
  decide +kernel

private theorem partP583k17h17_67 : entry false policyP583k17h17 17 17 68869 68294 4 949409 49137 61421 = true := by
  decide +kernel

private theorem partP583k17h17_68 : entry false policyP583k17h17 17 17 68294 67561 4 606631550594 49137 61421 = true := by
  decide +kernel

private theorem partP583k17h17_69 : entry false policyP583k17h17 17 17 67561 66470 4 609673546644 49137 61421 = true := by
  decide +kernel

private theorem partP583k17h17_70 : entry false policyP583k17h17 17 17 66470 64808 4 614209540664 49137 61421 = true := by
  decide +kernel

private theorem partP583k17h17_71 : entry false policyP583k17h17 17 17 64808 62356 4 621143531314 49137 61421 = true := by
  decide +kernel

private theorem partP583k17h17_72 : entry false policyP583k17h17 17 17 62356 58613 4 631415516944 49137 61421 = true := by
  decide +kernel

private theorem partP583k17h17_73 : entry false policyP583k17h17 17 17 58613 52940 4 647207493552 49137 61421 = true := by
  decide +kernel

private theorem partP583k17h17_74 : entry false policyP583k17h17 17 17 52940 44249 4 671393454060 49137 61421 = true := by
  decide +kernel

private theorem partP583k17h17_75 : entry false policyP583k17h17 17 17 44249 30613 4 709071380544 49137 61421 = true := by
  decide +kernel

private theorem partP583k17h17_76 : entry false policyP583k17h17 17 17 30613 6674 4 427928 49137 61421 = true := by
  decide +kernel

private theorem chainP583k17h17_77 : ChainAt false policyP583k17h17 17 17 6674 49137 61421 :=
  ChainAt.close (by decide +kernel : min 61421 (Maple.exteriorCost 6674) < 49137)

private theorem partP583k17h17_78 : entry false policyP583k17h17 17 17 69892 68847 4 927599 61421 73705 = true := by
  decide +kernel

private theorem partP583k17h17_79 : entry false policyP583k17h17 17 17 68847 68226 4 917097 61421 73705 = true := by
  decide +kernel

private theorem partP583k17h17_80 : entry false policyP583k17h17 17 17 68226 67720 5 910789 61421 73705 = true := by
  decide +kernel

private theorem partP583k17h17_81 : entry false policyP583k17h17 17 17 67720 67335 5 905611 61421 73705 = true := by
  decide +kernel

private theorem partP583k17h17_82 : entry false policyP583k17h17 17 17 67335 66996 4 564505466152 61421 73705 = true := by
  decide +kernel

private theorem partP583k17h17_83 : entry false policyP583k17h17 17 17 66996 66494 4 565903464044 61421 73705 = true := by
  decide +kernel

private theorem partP583k17h17_84 : entry false policyP583k17h17 17 17 66494 65687 4 567979460898 61421 73705 = true := by
  decide +kernel

private theorem partP583k17h17_85 : entry false policyP583k17h17 17 17 65687 64492 4 571317455768 61421 73705 = true := by
  decide +kernel

private theorem partP583k17h17_86 : entry false policyP583k17h17 17 17 64492 62730 4 576273448006 61421 73705 = true := by
  decide +kernel

private theorem partP583k17h17_87 : entry false policyP583k17h17 17 17 62730 59996 4 583603436180 61421 73705 = true := by
  decide +kernel

private theorem partP583k17h17_88 : entry false policyP583k17h17 17 17 59996 55897 4 595033416840 61421 73705 = true := by
  decide +kernel

private theorem partP583k17h17_89 : entry false policyP583k17h17 17 17 55897 49551 4 612299385238 61421 73705 = true := by
  decide +kernel

private theorem partP583k17h17_90 : entry false policyP583k17h17 17 17 49551 39691 4 639347328316 61421 73705 = true := by
  decide +kernel

private theorem partP583k17h17_91 : entry false policyP583k17h17 17 17 39691 23630 4 682167206988 61421 73705 = true := by
  decide +kernel

private theorem chainP583k17h17_92 : ChainAt false policyP583k17h17 17 17 23630 61421 73705 :=
  ChainAt.close (by decide +kernel : min 73705 (Maple.exteriorCost 23630) < 61421)

private theorem chainP583k17h17_89 : ChainAt false policyP583k17h17 17 17 55897 61421 73705 :=
  ChainAt.cons partP583k17h17_89 (ChainAt.cons partP583k17h17_90 (ChainAt.cons partP583k17h17_91 (chainP583k17h17_92)))

private theorem chainP583k17h17_65 : ChainAt false policyP583k17h17 17 17 69892 49137 73705 :=
  ChainAt.split (mid:=61421) (ChainAt.cons partP583k17h17_66 (ChainAt.cons partP583k17h17_67 (ChainAt.cons partP583k17h17_68 (ChainAt.cons partP583k17h17_69 (ChainAt.cons partP583k17h17_70 (ChainAt.cons partP583k17h17_71 (ChainAt.cons partP583k17h17_72 (ChainAt.cons partP583k17h17_73 (ChainAt.cons partP583k17h17_74 (ChainAt.cons partP583k17h17_75 (ChainAt.cons partP583k17h17_76 (chainP583k17h17_77)))))))))))) (ChainAt.cons partP583k17h17_78 (ChainAt.cons partP583k17h17_79 (ChainAt.cons partP583k17h17_80 (ChainAt.cons partP583k17h17_81 (ChainAt.cons partP583k17h17_82 (ChainAt.cons partP583k17h17_83 (ChainAt.cons partP583k17h17_84 (ChainAt.cons partP583k17h17_85 (ChainAt.cons partP583k17h17_86 (ChainAt.cons partP583k17h17_87 (ChainAt.cons partP583k17h17_88 (chainP583k17h17_89))))))))))))

private theorem chainP583k17h17_63 : ChainAt false policyP583k17h17 17 17 70645 49137 73705 :=
  ChainAt.cons partP583k17h17_63 (ChainAt.cons partP583k17h17_64 (chainP583k17h17_65))

private theorem partP583k17h17_93 : entry false policyP583k17h17 17 17 73199 71415 4 927629 73705 98274 = true := by
  decide +kernel

private theorem partP583k17h17_94 : entry false policyP583k17h17 17 17 71415 70433 4 909031 73705 98274 = true := by
  decide +kernel

private theorem partP583k17h17_95 : entry false policyP583k17h17 17 17 70433 69845 4 898597 73705 98274 = true := by
  decide +kernel

private theorem partP583k17h17_96 : entry false policyP583k17h17 17 17 69845 69532 4 892279 73705 98274 = true := by
  decide +kernel

private theorem partP583k17h17_98 : entry false policyP583k17h17 17 17 69532 68243 5 888893 73705 85989 = true := by
  decide +kernel

private theorem partP583k17h17_99 : entry false policyP583k17h17 17 17 68243 67148 5 874785 73705 85989 = true := by
  decide +kernel

private theorem partP583k17h17_100 : entry false policyP583k17h17 17 17 67148 66304 5 862581 73705 85989 = true := by
  decide +kernel

private theorem partP583k17h17_101 : entry false policyP583k17h17 17 17 66304 65551 5 853029 73705 85989 = true := by
  decide +kernel

private theorem partP583k17h17_102 : entry false policyP583k17h17 17 17 65551 64931 5 844395 73705 85989 = true := by
  decide +kernel

private theorem partP583k17h17_103 : entry false policyP583k17h17 17 17 64931 64105 4 528539365742 73705 85989 = true := by
  decide +kernel

private theorem partP583k17h17_104 : entry false policyP583k17h17 17 17 64105 62861 4 531947359454 73705 85989 = true := by
  decide +kernel

private theorem partP583k17h17_105 : entry false policyP583k17h17 17 17 62861 60914 4 537087349722 73705 85989 = true := by
  decide +kernel

private theorem partP583k17h17_106 : entry false policyP583k17h17 17 17 60914 57932 4 545163333824 73705 85989 = true := by
  decide +kernel

private theorem partP583k17h17_107 : entry false policyP583k17h17 17 17 57932 53354 4 557595307682 73705 85989 = true := by
  decide +kernel

private theorem partP583k17h17_108 : entry false policyP583k17h17 17 17 53354 46177 4 576841262320 73705 85989 = true := by
  decide +kernel

private theorem partP583k17h17_109 : entry false policyP583k17h17 17 17 46177 34511 4 607415171762 73705 85989 = true := by
  decide +kernel

private theorem chainP583k17h17_110 : ChainAt false policyP583k17h17 17 17 34511 73705 85989 :=
  ChainAt.close (by decide +kernel : min 85989 (Maple.exteriorCost 34511) < 73705)

private theorem chainP583k17h17_109 : ChainAt false policyP583k17h17 17 17 46177 73705 85989 :=
  ChainAt.cons partP583k17h17_109 (chainP583k17h17_110)

private theorem partP583k17h17_111 : entry false policyP583k17h17 17 17 69532 67536 5 849417 85989 98274 = true := by
  decide +kernel

private theorem partP583k17h17_112 : entry false policyP583k17h17 17 17 67536 65748 5 825291 85989 98274 = true := by
  decide +kernel

private theorem partP583k17h17_113 : entry false policyP583k17h17 17 17 65748 64172 5 802891 85989 98274 = true := by
  decide +kernel

private theorem partP583k17h17_114 : entry false policyP583k17h17 17 17 64172 62745 5 782463 85989 98274 = true := by
  decide +kernel

private theorem partP583k17h17_115 : entry false policyP583k17h17 17 17 62745 61268 4 491857255210 85989 98274 = true := by
  decide +kernel

private theorem partP583k17h17_116 : entry false policyP583k17h17 17 17 61268 58976 4 497939240836 85989 98274 = true := by
  decide +kernel

private theorem partP583k17h17_117 : entry false policyP583k17h17 17 17 58976 55416 4 507417217022 85989 98274 = true := by
  decide +kernel

private theorem partP583k17h17_118 : entry false policyP583k17h17 17 17 55416 49657 4 522231175548 85989 98274 = true := by
  decide +kernel

private theorem partP583k17h17_119 : entry false policyP583k17h17 17 17 49657 40176 4 546441090950 85989 98274 = true := by
  decide +kernel

private theorem chainP583k17h17_120 : ChainAt false policyP583k17h17 17 17 40176 85989 98274 :=
  ChainAt.close (by decide +kernel : min 98274 (Maple.exteriorCost 40176) < 85989)

private theorem chainP583k17h17_97 : ChainAt false policyP583k17h17 17 17 69532 73705 98274 :=
  ChainAt.split (mid:=85989) (ChainAt.cons partP583k17h17_98 (ChainAt.cons partP583k17h17_99 (ChainAt.cons partP583k17h17_100 (ChainAt.cons partP583k17h17_101 (ChainAt.cons partP583k17h17_102 (ChainAt.cons partP583k17h17_103 (ChainAt.cons partP583k17h17_104 (ChainAt.cons partP583k17h17_105 (ChainAt.cons partP583k17h17_106 (ChainAt.cons partP583k17h17_107 (ChainAt.cons partP583k17h17_108 (chainP583k17h17_109)))))))))))) (ChainAt.cons partP583k17h17_111 (ChainAt.cons partP583k17h17_112 (ChainAt.cons partP583k17h17_113 (ChainAt.cons partP583k17h17_114 (ChainAt.cons partP583k17h17_115 (ChainAt.cons partP583k17h17_116 (ChainAt.cons partP583k17h17_117 (ChainAt.cons partP583k17h17_118 (ChainAt.cons partP583k17h17_119 (chainP583k17h17_120))))))))))

private theorem chainP583k17h17_95 : ChainAt false policyP583k17h17 17 17 70433 73705 98274 :=
  ChainAt.cons partP583k17h17_95 (ChainAt.cons partP583k17h17_96 (chainP583k17h17_97))

private theorem chainP583k17h17_60 : ChainAt false policyP583k17h17 17 17 73199 49137 98274 :=
  ChainAt.split (mid:=73705) (ChainAt.cons partP583k17h17_61 (ChainAt.cons partP583k17h17_62 (chainP583k17h17_63))) (ChainAt.cons partP583k17h17_93 (ChainAt.cons partP583k17h17_94 (chainP583k17h17_95)))

private theorem chainP583k17h17_19 : ChainAt false policyP583k17h17 17 17 77460 0 98274 :=
  ChainAt.split (mid:=49137) (ChainAt.cons partP583k17h17_20 (ChainAt.cons partP583k17h17_21 (ChainAt.cons partP583k17h17_22 (ChainAt.cons partP583k17h17_23 (chainP583k17h17_24))))) (ChainAt.cons partP583k17h17_56 (ChainAt.cons partP583k17h17_57 (ChainAt.cons partP583k17h17_58 (ChainAt.cons partP583k17h17_59 (chainP583k17h17_60)))))

private theorem partP583k17h17_121 : entry false policyP583k17h17 17 17 88616 84381 4 1018775 98274 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_122 : entry false policyP583k17h17 17 17 84381 81081 4 976291 98274 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_123 : entry false policyP583k17h17 17 17 81081 78772 4 941501 98274 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_124 : entry false policyP583k17h17 17 17 78772 77036 4 916155 98274 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_125 : entry false policyP583k17h17 17 17 77036 75759 4 896491 98274 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_126 : entry false policyP583k17h17 17 17 75759 74842 4 881663 98274 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_127 : entry false policyP583k17h17 17 17 74842 74094 4 870815 98274 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_128 : entry false policyP583k17h17 17 17 74094 73521 4 861833 98274 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_129 : entry false policyP583k17h17 17 17 73521 73105 4 854869 98274 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_130 : entry false policyP583k17h17 17 17 73105 72776 4 849767 98274 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_131 : entry false policyP583k17h17 17 17 72776 72549 4 845703 98274 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_133 : entry false policyP583k17h17 17 17 72549 70750 4 842885 98274 127888 = true := by
  decide +kernel

private theorem partP583k17h17_134 : entry false policyP583k17h17 17 17 70750 68972 5 820091 98274 127888 = true := by
  decide +kernel

private theorem partP583k17h17_135 : entry false policyP583k17h17 17 17 68972 67330 5 796709 98274 127888 = true := by
  decide +kernel

private theorem partP583k17h17_136 : entry false policyP583k17h17 17 17 67330 65867 5 774271 98274 127888 = true := by
  decide +kernel

private theorem partP583k17h17_137 : entry false policyP583k17h17 17 17 65867 64401 5 753513 98274 127888 = true := by
  decide +kernel

private theorem partP583k17h17_138 : entry false policyP583k17h17 17 17 64401 63042 5 731901 98274 127888 = true := by
  decide +kernel

private theorem partP583k17h17_139 : entry false policyP583k17h17 17 17 63042 61453 5 711051 98274 127888 = true := by
  decide +kernel

private theorem partP583k17h17_140 : entry false policyP583k17h17 17 17 61453 59752 5 685537 98274 127888 = true := by
  decide +kernel

private theorem partP583k17h17_141 : entry false policyP583k17h17 17 17 59752 57976 5 656647 98274 127888 = true := by
  decide +kernel

private theorem partP583k17h17_142 : entry false policyP583k17h17 17 17 57976 55810 5 624389 98274 127888 = true := by
  decide +kernel

private theorem partP583k17h17_143 : entry false policyP583k17h17 17 17 55810 51981 4 581372 98274 127888 = true := by
  decide +kernel

private theorem partP583k17h17_144 : entry false policyP583k17h17 17 17 51981 43374 4 490876980996 98274 127888 = true := by
  decide +kernel

private theorem chainP583k17h17_145 : ChainAt false policyP583k17h17 17 17 43374 98274 127888 :=
  ChainAt.close (by decide +kernel : min 127888 (Maple.exteriorCost 43374) < 98274)

private theorem chainP583k17h17_134 : ChainAt false policyP583k17h17 17 17 70750 98274 127888 :=
  ChainAt.cons partP583k17h17_134 (ChainAt.cons partP583k17h17_135 (ChainAt.cons partP583k17h17_136 (ChainAt.cons partP583k17h17_137 (ChainAt.cons partP583k17h17_138 (ChainAt.cons partP583k17h17_139 (ChainAt.cons partP583k17h17_140 (ChainAt.cons partP583k17h17_141 (ChainAt.cons partP583k17h17_142 (ChainAt.cons partP583k17h17_143 (ChainAt.cons partP583k17h17_144 (chainP583k17h17_145)))))))))))

private theorem partP583k17h17_146 : entry false policyP583k17h17 17 17 72549 66915 5 709955 127888 1000000 = true := by
  decide +kernel

private theorem partP583k17h17_147 : entry false policyP583k17h17 17 17 66915 58852 5 595379 127888 1000000 = true := by
  decide +kernel

private theorem chainP583k17h17_148 : ChainAt false policyP583k17h17 17 17 58852 127888 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 58852) < 127888)

private theorem chainP583k17h17_147 : ChainAt false policyP583k17h17 17 17 66915 127888 1000000 :=
  ChainAt.cons partP583k17h17_147 (chainP583k17h17_148)

private theorem chainP583k17h17_132 : ChainAt false policyP583k17h17 17 17 72549 98274 1000000 :=
  ChainAt.split (mid:=127888) (ChainAt.cons partP583k17h17_133 (chainP583k17h17_134)) (ChainAt.cons partP583k17h17_146 (chainP583k17h17_147))

private theorem chainP583k17h17_13 : ChainAt false policyP583k17h17 17 17 88616 0 1000000 :=
  ChainAt.split (mid:=98274) (ChainAt.cons partP583k17h17_14 (ChainAt.cons partP583k17h17_15 (ChainAt.cons partP583k17h17_16 (ChainAt.cons partP583k17h17_17 (ChainAt.cons partP583k17h17_18 (chainP583k17h17_19)))))) (ChainAt.cons partP583k17h17_121 (ChainAt.cons partP583k17h17_122 (ChainAt.cons partP583k17h17_123 (ChainAt.cons partP583k17h17_124 (ChainAt.cons partP583k17h17_125 (ChainAt.cons partP583k17h17_126 (ChainAt.cons partP583k17h17_127 (ChainAt.cons partP583k17h17_128 (ChainAt.cons partP583k17h17_129 (ChainAt.cons partP583k17h17_130 (ChainAt.cons partP583k17h17_131 (chainP583k17h17_132))))))))))))

private theorem coverP583k17h17 : Covers false policyP583k17h17 17 17 :=
  ChainAt.cons partP583k17h17_0 (ChainAt.cons partP583k17h17_1 (ChainAt.cons partP583k17h17_2 (ChainAt.cons partP583k17h17_3 (ChainAt.cons partP583k17h17_4 (ChainAt.cons partP583k17h17_5 (ChainAt.cons partP583k17h17_6 (ChainAt.cons partP583k17h17_7 (ChainAt.cons partP583k17h17_8 (ChainAt.cons partP583k17h17_9 (ChainAt.cons partP583k17h17_10 (ChainAt.cons partP583k17h17_11 (ChainAt.cons partP583k17h17_12 (chainP583k17h17_13)))))))))))))

theorem rangeP583k17h17 : Section false 583 586 17 17 :=
  section_of (p:=9962) (u:=98957) (P:=35573) coverP583k17h17 tollP583k17h17 gainP583k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
