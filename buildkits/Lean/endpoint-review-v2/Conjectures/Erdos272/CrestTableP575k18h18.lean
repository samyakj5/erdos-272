module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 575 to 578, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP575k18h18 : Mid.Policy := ⟨575, 578, 8, 5, 10368, 99458, false⟩

private theorem gainP575k18h18 : WorstPoint.Gram.checkGain false 18 36316 575 4 = true := by
  decide +kernel

private theorem tollP575k18h18 : WorstPoint.crestToll policyP575k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP575k18h18_0 : entry false policyP575k18h18 18 18 254000 171674 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_1 : entry false policyP575k18h18 18 18 171674 151057 4 1660855 0 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_2 : entry false policyP575k18h18 18 18 151057 141081 4 1558155 0 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_3 : entry false policyP575k18h18 18 18 141081 136054 4 1505943 0 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_4 : entry false policyP575k18h18 18 18 136054 133435 4 1478931 0 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_5 : entry false policyP575k18h18 18 18 133435 132171 4 1464663 0 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_6 : entry false policyP575k18h18 18 18 132171 131544 4 1457725 0 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_7 : entry false policyP575k18h18 18 18 131544 131268 4 1454271 0 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_9 : entry false policyP575k18h18 18 18 131268 122418 4 1452749 0 155425 = true := by
  decide +kernel

private theorem partP575k18h18_10 : entry false policyP575k18h18 18 18 122418 114850 4 1403043 0 155425 = true := by
  decide +kernel

private theorem partP575k18h18_11 : entry false policyP575k18h18 18 18 114850 109938 4 1359093 0 155425 = true := by
  decide +kernel

private theorem partP575k18h18_12 : entry false policyP575k18h18 18 18 109938 107514 4 1329787 0 155425 = true := by
  decide +kernel

private theorem partP575k18h18_13 : entry false policyP575k18h18 18 18 107514 106014 5 1315085 0 155425 = true := by
  decide +kernel

private theorem partP575k18h18_14 : entry false policyP575k18h18 18 18 106014 105188 5 1305903 0 155425 = true := by
  decide +kernel

private theorem partP575k18h18_15 : entry false policyP575k18h18 18 18 105188 104764 5 1300819 0 155425 = true := by
  decide +kernel

private theorem partP575k18h18_17 : entry false policyP575k18h18 18 18 104764 100135 5 1298203 0 77712 = true := by
  decide +kernel

private theorem partP575k18h18_18 : entry false policyP575k18h18 18 18 100135 97288 5 1269277 0 77712 = true := by
  decide +kernel

private theorem partP575k18h18_19 : entry false policyP575k18h18 18 18 97288 95615 5 1251153 0 77712 = true := by
  decide +kernel

private theorem partP575k18h18_20 : entry false policyP575k18h18 18 18 95615 94625 5 1240379 0 77712 = true := by
  decide +kernel

private theorem partP575k18h18_21 : entry false policyP575k18h18 18 18 94625 94026 5 1233959 0 77712 = true := by
  decide +kernel

private theorem partP575k18h18_22 : entry false policyP575k18h18 18 18 94026 93702 5 1230059 0 77712 = true := by
  decide +kernel

private theorem partP575k18h18_23 : entry false policyP575k18h18 18 18 93702 93365 5 1227943 0 77712 = true := by
  decide +kernel

private theorem partP575k18h18_25 : entry false policyP575k18h18 18 18 93365 90534 5 1225739 0 38856 = true := by
  decide +kernel

private theorem partP575k18h18_26 : entry false policyP575k18h18 18 18 90534 88556 4 694393901458 0 38856 = true := by
  decide +kernel

private theorem partP575k18h18_27 : entry false policyP575k18h18 18 18 88556 85946 4 702431896276 0 38856 = true := by
  decide +kernel

private theorem partP575k18h18_28 : entry false policyP575k18h18 18 18 85946 82453 4 713091889262 0 38856 = true := by
  decide +kernel

private theorem partP575k18h18_29 : entry false policyP575k18h18 18 18 82453 77799 4 727447879542 0 38856 = true := by
  decide +kernel

private theorem partP575k18h18_30 : entry false policyP575k18h18 18 18 77799 71612 4 746743865952 0 38856 = true := by
  decide +kernel

private theorem partP575k18h18_31 : entry false policyP575k18h18 18 18 71612 63400 4 772699846626 0 38856 = true := by
  decide +kernel

private theorem partP575k18h18_32 : entry false policyP575k18h18 18 18 63400 52486 4 807709818394 0 38856 = true := by
  decide +kernel

private theorem partP575k18h18_33 : entry false policyP575k18h18 18 18 52486 37921 4 855287775190 0 38856 = true := by
  decide +kernel

private theorem partP575k18h18_34 : entry false policyP575k18h18 18 18 37921 16865 4 782444 0 38856 = true := by
  decide +kernel

private theorem partP575k18h18_35 : entry false policyP575k18h18 18 18 16865 0 2 522972 0 38856 = true := by
  decide +kernel

private theorem chainP575k18h18_27 : ChainAt false policyP575k18h18 18 18 88556 0 38856 :=
  ChainAt.cons partP575k18h18_27 (ChainAt.cons partP575k18h18_28 (ChainAt.cons partP575k18h18_29 (ChainAt.cons partP575k18h18_30 (ChainAt.cons partP575k18h18_31 (ChainAt.cons partP575k18h18_32 (ChainAt.cons partP575k18h18_33 (ChainAt.cons partP575k18h18_34 (ChainAt.endAt partP575k18h18_35))))))))

private theorem partP575k18h18_36 : entry false policyP575k18h18 18 18 93365 91366 5 1171651 38856 77712 = true := by
  decide +kernel

private theorem partP575k18h18_37 : entry false policyP575k18h18 18 18 91366 90184 5 1156885 38856 77712 = true := by
  decide +kernel

private theorem partP575k18h18_38 : entry false policyP575k18h18 18 18 90184 89450 5 1148059 38856 77712 = true := by
  decide +kernel

private theorem partP575k18h18_39 : entry false policyP575k18h18 18 18 89450 89009 5 1142539 38856 77712 = true := by
  decide +kernel

private theorem partP575k18h18_40 : entry false policyP575k18h18 18 18 89009 88717 5 1139211 38856 77712 = true := by
  decide +kernel

private theorem partP575k18h18_42 : entry false policyP575k18h18 18 18 88717 86045 4 555533692532 38856 58284 = true := by
  decide +kernel

private theorem partP575k18h18_43 : entry false policyP575k18h18 18 18 86045 82497 4 566209682762 38856 58284 = true := by
  decide +kernel

private theorem partP575k18h18_44 : entry false policyP575k18h18 18 18 82497 77753 4 580473669238 38856 58284 = true := by
  decide +kernel

private theorem partP575k18h18_45 : entry false policyP575k18h18 18 18 77753 71453 4 599709650074 38856 58284 = true := by
  decide +kernel

private theorem partP575k18h18_46 : entry false policyP575k18h18 18 18 71453 63050 4 625551622436 38856 58284 = true := by
  decide +kernel

private theorem partP575k18h18_47 : entry false policyP575k18h18 18 18 63050 51823 4 660563580826 38856 58284 = true := by
  decide +kernel

private theorem partP575k18h18_48 : entry false policyP575k18h18 18 18 51823 36538 4 708373513722 38856 58284 = true := by
  decide +kernel

private theorem partP575k18h18_49 : entry false policyP575k18h18 18 18 36538 14840 4 610184 38856 58284 = true := by
  decide +kernel

private theorem chainP575k18h18_50 : ChainAt false policyP575k18h18 18 18 14840 38856 58284 :=
  ChainAt.close (by decide +kernel : min 58284 (Maple.exteriorCost 14840) < 38856)

private theorem partP575k18h18_51 : entry false policyP575k18h18 18 18 88717 87215 5 1103333 58284 77712 = true := by
  decide +kernel

private theorem partP575k18h18_52 : entry false policyP575k18h18 18 18 87215 86277 5 1091037 58284 77712 = true := by
  decide +kernel

private theorem partP575k18h18_53 : entry false policyP575k18h18 18 18 86277 85158 4 493015576290 58284 77712 = true := by
  decide +kernel

private theorem partP575k18h18_54 : entry false policyP575k18h18 18 18 85158 83674 4 497455571390 58284 77712 = true := by
  decide +kernel

private theorem partP575k18h18_55 : entry false policyP575k18h18 18 18 83674 81691 4 503359564766 58284 77712 = true := by
  decide +kernel

private theorem partP575k18h18_56 : entry false policyP575k18h18 18 18 81691 79082 4 511277555678 58284 77712 = true := by
  decide +kernel

private theorem partP575k18h18_57 : entry false policyP575k18h18 18 18 79082 75626 4 521739543276 58284 77712 = true := by
  decide +kernel

private theorem partP575k18h18_58 : entry false policyP575k18h18 18 18 75626 71035 4 535685526012 58284 77712 = true := by
  decide +kernel

private theorem partP575k18h18_59 : entry false policyP575k18h18 18 18 71035 64958 4 554365501412 58284 77712 = true := by
  decide +kernel

private theorem partP575k18h18_60 : entry false policyP575k18h18 18 18 64958 56887 4 579369465374 58284 77712 = true := by
  decide +kernel

private theorem partP575k18h18_61 : entry false policyP575k18h18 18 18 56887 45992 4 613085409556 58284 77712 = true := by
  decide +kernel

private theorem partP575k18h18_62 : entry false policyP575k18h18 18 18 45992 31040 4 659573311806 58284 77712 = true := by
  decide +kernel

private theorem partP575k18h18_63 : entry false policyP575k18h18 18 18 31040 3195 5 679485009220 58284 77712 = true := by
  decide +kernel

private theorem chainP575k18h18_64 : ChainAt false policyP575k18h18 18 18 3195 58284 77712 :=
  ChainAt.close (by decide +kernel : min 77712 (Maple.exteriorCost 3195) < 58284)

private theorem chainP575k18h18_61 : ChainAt false policyP575k18h18 18 18 56887 58284 77712 :=
  ChainAt.cons partP575k18h18_61 (ChainAt.cons partP575k18h18_62 (ChainAt.cons partP575k18h18_63 (chainP575k18h18_64)))

private theorem chainP575k18h18_41 : ChainAt false policyP575k18h18 18 18 88717 38856 77712 :=
  ChainAt.split (mid:=58284) (ChainAt.cons partP575k18h18_42 (ChainAt.cons partP575k18h18_43 (ChainAt.cons partP575k18h18_44 (ChainAt.cons partP575k18h18_45 (ChainAt.cons partP575k18h18_46 (ChainAt.cons partP575k18h18_47 (ChainAt.cons partP575k18h18_48 (ChainAt.cons partP575k18h18_49 (chainP575k18h18_50))))))))) (ChainAt.cons partP575k18h18_51 (ChainAt.cons partP575k18h18_52 (ChainAt.cons partP575k18h18_53 (ChainAt.cons partP575k18h18_54 (ChainAt.cons partP575k18h18_55 (ChainAt.cons partP575k18h18_56 (ChainAt.cons partP575k18h18_57 (ChainAt.cons partP575k18h18_58 (ChainAt.cons partP575k18h18_59 (ChainAt.cons partP575k18h18_60 (chainP575k18h18_61)))))))))))

private theorem chainP575k18h18_38 : ChainAt false policyP575k18h18 18 18 90184 38856 77712 :=
  ChainAt.cons partP575k18h18_38 (ChainAt.cons partP575k18h18_39 (ChainAt.cons partP575k18h18_40 (chainP575k18h18_41)))

private theorem chainP575k18h18_24 : ChainAt false policyP575k18h18 18 18 93365 0 77712 :=
  ChainAt.split (mid:=38856) (ChainAt.cons partP575k18h18_25 (ChainAt.cons partP575k18h18_26 (chainP575k18h18_27))) (ChainAt.cons partP575k18h18_36 (ChainAt.cons partP575k18h18_37 (chainP575k18h18_38)))

private theorem partP575k18h18_65 : entry false policyP575k18h18 18 18 104764 101638 5 1197533 77712 155425 = true := by
  decide +kernel

private theorem partP575k18h18_66 : entry false policyP575k18h18 18 18 101638 99631 5 1173169 77712 155425 = true := by
  decide +kernel

private theorem partP575k18h18_67 : entry false policyP575k18h18 18 18 99631 98198 5 1157213 77712 155425 = true := by
  decide +kernel

private theorem partP575k18h18_68 : entry false policyP575k18h18 18 18 98198 97247 5 1145663 77712 155425 = true := by
  decide +kernel

private theorem partP575k18h18_69 : entry false policyP575k18h18 18 18 97247 96680 5 1137921 77712 155425 = true := by
  decide +kernel

private theorem partP575k18h18_70 : entry false policyP575k18h18 18 18 96680 96208 5 1133277 77712 155425 = true := by
  decide +kernel

private theorem partP575k18h18_71 : entry false policyP575k18h18 18 18 96208 95928 5 1129393 77712 155425 = true := by
  decide +kernel

private theorem partP575k18h18_73 : entry false policyP575k18h18 18 18 95928 93464 5 1127083 77712 116568 = true := by
  decide +kernel

private theorem partP575k18h18_74 : entry false policyP575k18h18 18 18 93464 91796 5 1106503 77712 116568 = true := by
  decide +kernel

private theorem partP575k18h18_75 : entry false policyP575k18h18 18 18 91796 90754 5 1092315 77712 116568 = true := by
  decide +kernel

private theorem partP575k18h18_76 : entry false policyP575k18h18 18 18 90754 90048 5 1083341 77712 116568 = true := by
  decide +kernel

private theorem partP575k18h18_77 : entry false policyP575k18h18 18 18 90048 89617 5 1077211 77712 116568 = true := by
  decide +kernel

private theorem partP575k18h18_78 : entry false policyP575k18h18 18 18 89617 89344 5 1073449 77712 116568 = true := by
  decide +kernel

private theorem partP575k18h18_80 : entry false policyP575k18h18 18 18 89344 87607 5 1071057 77712 97140 = true := by
  decide +kernel

private theorem partP575k18h18_81 : entry false policyP575k18h18 18 18 87607 86480 5 1055693 77712 97140 = true := by
  decide +kernel

private theorem partP575k18h18_82 : entry false policyP575k18h18 18 18 86480 85716 5 1045581 77712 97140 = true := by
  decide +kernel

private theorem partP575k18h18_83 : entry false policyP575k18h18 18 18 85716 85158 5 1038661 77712 97140 = true := by
  decide +kernel

private theorem partP575k18h18_84 : entry false policyP575k18h18 18 18 85158 84793 5 1033573 77712 97140 = true := by
  decide +kernel

private theorem partP575k18h18_85 : entry false policyP575k18h18 18 18 84793 84537 5 1030227 77712 97140 = true := by
  decide +kernel

private theorem partP575k18h18_87 : entry false policyP575k18h18 18 18 84537 82589 4 428209456080 77712 87426 = true := by
  decide +kernel

private theorem partP575k18h18_88 : entry false policyP575k18h18 18 18 82589 79962 4 435897445646 77712 87426 = true := by
  decide +kernel

private theorem partP575k18h18_89 : entry false policyP575k18h18 18 18 79962 76454 4 446309430986 77712 87426 = true := by
  decide +kernel

private theorem partP575k18h18_90 : entry false policyP575k18h18 18 18 76454 71763 4 460297410258 77712 87426 = true := by
  decide +kernel

private theorem partP575k18h18_91 : entry false policyP575k18h18 18 18 71763 65379 4 479159380164 77712 87426 = true := by
  decide +kernel

private theorem partP575k18h18_92 : entry false policyP575k18h18 18 18 65379 56743 4 505119333772 77712 87426 = true := by
  decide +kernel

private theorem partP575k18h18_93 : entry false policyP575k18h18 18 18 56743 44791 4 540797256820 77712 87426 = true := by
  decide +kernel

private theorem partP575k18h18_94 : entry false policyP575k18h18 18 18 44791 26679 5 547413051480 77712 87426 = true := by
  decide +kernel

private theorem chainP575k18h18_95 : ChainAt false policyP575k18h18 18 18 26679 77712 87426 :=
  ChainAt.close (by decide +kernel : min 87426 (Maple.exteriorCost 26679) < 77712)

private theorem chainP575k18h18_89 : ChainAt false policyP575k18h18 18 18 79962 77712 87426 :=
  ChainAt.cons partP575k18h18_89 (ChainAt.cons partP575k18h18_90 (ChainAt.cons partP575k18h18_91 (ChainAt.cons partP575k18h18_92 (ChainAt.cons partP575k18h18_93 (ChainAt.cons partP575k18h18_94 (chainP575k18h18_95))))))

private theorem partP575k18h18_96 : entry false policyP575k18h18 18 18 84537 83361 5 1005261 87426 97140 = true := by
  decide +kernel

private theorem partP575k18h18_97 : entry false policyP575k18h18 18 18 83361 82042 4 397193390994 87426 97140 = true := by
  decide +kernel

private theorem partP575k18h18_98 : entry false policyP575k18h18 18 18 82042 80267 4 402381383138 87426 97140 = true := by
  decide +kernel

private theorem partP575k18h18_99 : entry false policyP575k18h18 18 18 80267 77927 4 409385372246 87426 97140 = true := by
  decide +kernel

private theorem partP575k18h18_100 : entry false policyP575k18h18 18 18 77927 74751 4 418655357278 87426 97140 = true := by
  decide +kernel

private theorem partP575k18h18_101 : entry false policyP575k18h18 18 18 74751 70462 4 431305335740 87426 97140 = true := by
  decide +kernel

private theorem partP575k18h18_102 : entry false policyP575k18h18 18 18 70462 64646 4 448515304046 87426 97140 = true := by
  decide +kernel

private theorem partP575k18h18_103 : entry false policyP575k18h18 18 18 64646 56666 4 472095255024 87426 97140 = true := by
  decide +kernel

private theorem partP575k18h18_104 : entry false policyP575k18h18 18 18 56666 45255 5 462379128410 87426 97140 = true := by
  decide +kernel

private theorem partP575k18h18_105 : entry false policyP575k18h18 18 18 45255 25887 5 509248922654 87426 97140 = true := by
  decide +kernel

private theorem chainP575k18h18_106 : ChainAt false policyP575k18h18 18 18 25887 87426 97140 :=
  ChainAt.close (by decide +kernel : min 97140 (Maple.exteriorCost 25887) < 87426)

private theorem chainP575k18h18_98 : ChainAt false policyP575k18h18 18 18 82042 87426 97140 :=
  ChainAt.cons partP575k18h18_98 (ChainAt.cons partP575k18h18_99 (ChainAt.cons partP575k18h18_100 (ChainAt.cons partP575k18h18_101 (ChainAt.cons partP575k18h18_102 (ChainAt.cons partP575k18h18_103 (ChainAt.cons partP575k18h18_104 (ChainAt.cons partP575k18h18_105 (chainP575k18h18_106))))))))

private theorem chainP575k18h18_86 : ChainAt false policyP575k18h18 18 18 84537 77712 97140 :=
  ChainAt.split (mid:=87426) (ChainAt.cons partP575k18h18_87 (ChainAt.cons partP575k18h18_88 (chainP575k18h18_89))) (ChainAt.cons partP575k18h18_96 (ChainAt.cons partP575k18h18_97 (chainP575k18h18_98)))

private theorem partP575k18h18_107 : entry false policyP575k18h18 18 18 89344 87391 5 1028531 97140 116568 = true := by
  decide +kernel

private theorem partP575k18h18_108 : entry false policyP575k18h18 18 18 87391 86034 5 1009507 97140 116568 = true := by
  decide +kernel

private theorem partP575k18h18_109 : entry false policyP575k18h18 18 18 86034 85042 5 996021 97140 116568 = true := by
  decide +kernel

private theorem partP575k18h18_110 : entry false policyP575k18h18 18 18 85042 84328 5 986015 97140 116568 = true := by
  decide +kernel

private theorem partP575k18h18_111 : entry false policyP575k18h18 18 18 84328 83802 5 978735 97140 116568 = true := by
  decide +kernel

private theorem partP575k18h18_112 : entry false policyP575k18h18 18 18 83802 83447 5 973329 97140 116568 = true := by
  decide +kernel

private theorem partP575k18h18_113 : entry false policyP575k18h18 18 18 83447 83199 5 969657 97140 116568 = true := by
  decide +kernel

private theorem partP575k18h18_115 : entry false policyP575k18h18 18 18 83199 82160 5 967083 97140 106854 = true := by
  decide +kernel

private theorem partP575k18h18_116 : entry false policyP575k18h18 18 18 82160 81378 4 366393322592 97140 106854 = true := by
  decide +kernel

private theorem partP575k18h18_117 : entry false policyP575k18h18 18 18 81378 80342 4 369459317364 97140 106854 = true := by
  decide +kernel

private theorem partP575k18h18_118 : entry false policyP575k18h18 18 18 80342 78952 4 373529310302 97140 106854 = true := by
  decide +kernel

private theorem partP575k18h18_119 : entry false policyP575k18h18 18 18 78952 77059 4 379003300572 97140 106854 = true := by
  decide +kernel

private theorem partP575k18h18_120 : entry false policyP575k18h18 18 18 77059 74509 4 386483286818 97140 106854 = true := by
  decide +kernel

private theorem partP575k18h18_121 : entry false policyP575k18h18 18 18 74509 71059 4 396601267272 97140 106854 = true := by
  decide +kernel

private theorem partP575k18h18_122 : entry false policyP575k18h18 18 18 71059 66344 4 410373238694 97140 106854 = true := by
  decide +kernel

private theorem partP575k18h18_123 : entry false policyP575k18h18 18 18 66344 59728 5 387857153210 97140 106854 = true := by
  decide +kernel

private theorem partP575k18h18_124 : entry false policyP575k18h18 18 18 59728 49961 5 414233077074 97140 106854 = true := by
  decide +kernel

private theorem partP575k18h18_125 : entry false policyP575k18h18 18 18 49961 33363 5 453824896566 97140 106854 = true := by
  decide +kernel

private theorem chainP575k18h18_126 : ChainAt false policyP575k18h18 18 18 33363 97140 106854 :=
  ChainAt.close (by decide +kernel : min 106854 (Maple.exteriorCost 33363) < 97140)

private theorem chainP575k18h18_116 : ChainAt false policyP575k18h18 18 18 82160 97140 106854 :=
  ChainAt.cons partP575k18h18_116 (ChainAt.cons partP575k18h18_117 (ChainAt.cons partP575k18h18_118 (ChainAt.cons partP575k18h18_119 (ChainAt.cons partP575k18h18_120 (ChainAt.cons partP575k18h18_121 (ChainAt.cons partP575k18h18_122 (ChainAt.cons partP575k18h18_123 (ChainAt.cons partP575k18h18_124 (ChainAt.cons partP575k18h18_125 (chainP575k18h18_126))))))))))

private theorem partP575k18h18_127 : entry false policyP575k18h18 18 18 83199 81859 5 939731 106854 116568 = true := by
  decide +kernel

private theorem partP575k18h18_128 : entry false policyP575k18h18 18 18 81859 80791 5 924739 106854 116568 = true := by
  decide +kernel

private theorem partP575k18h18_129 : entry false policyP575k18h18 18 18 80791 80030 5 912559 106854 116568 = true := by
  decide +kernel

private theorem partP575k18h18_130 : entry false policyP575k18h18 18 18 80030 79369 4 339339243084 106854 116568 = true := by
  decide +kernel

private theorem partP575k18h18_131 : entry false policyP575k18h18 18 18 79369 78474 4 341929237928 106854 116568 = true := by
  decide +kernel

private theorem partP575k18h18_132 : entry false policyP575k18h18 18 18 78474 77257 4 345443230810 106854 116568 = true := by
  decide +kernel

private theorem partP575k18h18_133 : entry false policyP575k18h18 18 18 77257 75584 5 309803180436 106854 116568 = true := by
  decide +kernel

private theorem partP575k18h18_134 : entry false policyP575k18h18 18 18 75584 73229 5 316273166092 106854 116568 = true := by
  decide +kernel

private theorem partP575k18h18_135 : entry false policyP575k18h18 18 18 73229 69914 5 325413144714 106854 116568 = true := by
  decide +kernel

private theorem partP575k18h18_136 : entry false policyP575k18h18 18 18 69914 65151 5 338351111864 106854 116568 = true := by
  decide +kernel

private theorem partP575k18h18_137 : entry false policyP575k18h18 18 18 65151 58154 5 357085057268 106854 116568 = true := by
  decide +kernel

private theorem partP575k18h18_138 : entry false policyP575k18h18 18 18 58154 47102 5 384922950426 106854 116568 = true := by
  decide +kernel

private theorem chainP575k18h18_139 : ChainAt false policyP575k18h18 18 18 47102 106854 116568 :=
  ChainAt.close (by decide +kernel : min 116568 (Maple.exteriorCost 47102) < 106854)

private theorem chainP575k18h18_128 : ChainAt false policyP575k18h18 18 18 81859 106854 116568 :=
  ChainAt.cons partP575k18h18_128 (ChainAt.cons partP575k18h18_129 (ChainAt.cons partP575k18h18_130 (ChainAt.cons partP575k18h18_131 (ChainAt.cons partP575k18h18_132 (ChainAt.cons partP575k18h18_133 (ChainAt.cons partP575k18h18_134 (ChainAt.cons partP575k18h18_135 (ChainAt.cons partP575k18h18_136 (ChainAt.cons partP575k18h18_137 (ChainAt.cons partP575k18h18_138 (chainP575k18h18_139)))))))))))

private theorem chainP575k18h18_114 : ChainAt false policyP575k18h18 18 18 83199 97140 116568 :=
  ChainAt.split (mid:=106854) (ChainAt.cons partP575k18h18_115 (chainP575k18h18_116)) (ChainAt.cons partP575k18h18_127 (chainP575k18h18_128))

private theorem chainP575k18h18_79 : ChainAt false policyP575k18h18 18 18 89344 77712 116568 :=
  ChainAt.split (mid:=97140) (ChainAt.cons partP575k18h18_80 (ChainAt.cons partP575k18h18_81 (ChainAt.cons partP575k18h18_82 (ChainAt.cons partP575k18h18_83 (ChainAt.cons partP575k18h18_84 (ChainAt.cons partP575k18h18_85 (chainP575k18h18_86))))))) (ChainAt.cons partP575k18h18_107 (ChainAt.cons partP575k18h18_108 (ChainAt.cons partP575k18h18_109 (ChainAt.cons partP575k18h18_110 (ChainAt.cons partP575k18h18_111 (ChainAt.cons partP575k18h18_112 (ChainAt.cons partP575k18h18_113 (chainP575k18h18_114))))))))

private theorem chainP575k18h18_75 : ChainAt false policyP575k18h18 18 18 91796 77712 116568 :=
  ChainAt.cons partP575k18h18_75 (ChainAt.cons partP575k18h18_76 (ChainAt.cons partP575k18h18_77 (ChainAt.cons partP575k18h18_78 (chainP575k18h18_79))))

private theorem partP575k18h18_140 : entry false policyP575k18h18 18 18 95928 93148 5 1046991 116568 155425 = true := by
  decide +kernel

private theorem partP575k18h18_141 : entry false policyP575k18h18 18 18 93148 91052 5 1019065 116568 155425 = true := by
  decide +kernel

private theorem partP575k18h18_142 : entry false policyP575k18h18 18 18 91052 89617 5 997333 116568 155425 = true := by
  decide +kernel

private theorem partP575k18h18_143 : entry false policyP575k18h18 18 18 89617 88569 5 982087 116568 155425 = true := by
  decide +kernel

private theorem partP575k18h18_144 : entry false policyP575k18h18 18 18 88569 87836 5 970755 116568 155425 = true := by
  decide +kernel

private theorem partP575k18h18_145 : entry false policyP575k18h18 18 18 87836 87312 5 962723 116568 155425 = true := by
  decide +kernel

private theorem partP575k18h18_146 : entry false policyP575k18h18 18 18 87312 86889 5 956925 116568 155425 = true := by
  decide +kernel

private theorem partP575k18h18_147 : entry false policyP575k18h18 18 18 86889 86582 5 952213 116568 155425 = true := by
  decide +kernel

private theorem partP575k18h18_148 : entry false policyP575k18h18 18 18 86582 86359 5 948771 116568 155425 = true := by
  decide +kernel

private theorem partP575k18h18_150 : entry false policyP575k18h18 18 18 86359 84704 5 946263 116568 135996 = true := by
  decide +kernel

private theorem partP575k18h18_151 : entry false policyP575k18h18 18 18 84704 83407 5 927353 116568 135996 = true := by
  decide +kernel

private theorem partP575k18h18_152 : entry false policyP575k18h18 18 18 83407 82419 5 912163 116568 135996 = true := by
  decide +kernel

private theorem partP575k18h18_153 : entry false policyP575k18h18 18 18 82419 81635 5 900359 116568 135996 = true := by
  decide +kernel

private theorem partP575k18h18_154 : entry false policyP575k18h18 18 18 81635 81009 5 890841 116568 135996 = true := by
  decide +kernel

private theorem partP575k18h18_155 : entry false policyP575k18h18 18 18 81009 80554 5 883141 116568 135996 = true := by
  decide +kernel

private theorem partP575k18h18_156 : entry false policyP575k18h18 18 18 80554 80204 5 877485 116568 135996 = true := by
  decide +kernel

private theorem partP575k18h18_157 : entry false policyP575k18h18 18 18 80204 79909 5 873101 116568 135996 = true := by
  decide +kernel

private theorem partP575k18h18_158 : entry false policyP575k18h18 18 18 79909 79665 5 869383 116568 135996 = true := by
  decide +kernel

private theorem partP575k18h18_160 : entry false policyP575k18h18 18 18 79665 78565 5 866289 116568 126282 = true := by
  decide +kernel

private theorem partP575k18h18_161 : entry false policyP575k18h18 18 18 78565 77679 5 852155 116568 126282 = true := by
  decide +kernel

private theorem partP575k18h18_162 : entry false policyP575k18h18 18 18 77679 76522 5 273045113572 116568 126282 = true := by
  decide +kernel

private theorem partP575k18h18_163 : entry false policyP575k18h18 18 18 76522 74885 5 277493102492 116568 126282 = true := by
  decide +kernel

private theorem partP575k18h18_164 : entry false policyP575k18h18 18 18 74885 72554 5 283803086106 116568 126282 = true := by
  decide +kernel

private theorem partP575k18h18_165 : entry false policyP575k18h18 18 18 72554 69189 5 292823061138 116568 126282 = true := by
  decide +kernel

private theorem partP575k18h18_166 : entry false policyP575k18h18 18 18 69189 64172 5 305913020924 116568 126282 = true := by
  decide +kernel

private theorem partP575k18h18_167 : entry false policyP575k18h18 18 18 64172 56351 5 325586947668 116568 126282 = true := by
  decide +kernel

private theorem partP575k18h18_168 : entry false policyP575k18h18 18 18 56351 40172 5 356642746340 116568 126282 = true := by
  decide +kernel

private theorem chainP575k18h18_169 : ChainAt false policyP575k18h18 18 18 40172 116568 126282 :=
  ChainAt.close (by decide +kernel : min 126282 (Maple.exteriorCost 40172) < 116568)

private theorem partP575k18h18_170 : entry false policyP575k18h18 18 18 79665 77820 5 828939 126282 135996 = true := by
  decide +kernel

private theorem partP575k18h18_171 : entry false policyP575k18h18 18 18 77820 76166 5 802567 126282 135996 = true := by
  decide +kernel

private theorem partP575k18h18_172 : entry false policyP575k18h18 18 18 76166 74500 5 243847021638 126282 135996 = true := by
  decide +kernel

private theorem partP575k18h18_173 : entry false policyP575k18h18 18 18 74500 72073 5 250247001834 126282 135996 = true := by
  decide +kernel

private theorem partP575k18h18_174 : entry false policyP575k18h18 18 18 72073 68354 5 259602970320 126282 135996 = true := by
  decide +kernel

private theorem partP575k18h18_175 : entry false policyP575k18h18 18 18 68354 62521 5 274024913762 126282 135996 = true := by
  decide +kernel

private theorem partP575k18h18_176 : entry false policyP575k18h18 18 18 62521 51726 5 296848785020 126282 135996 = true := by
  decide +kernel

private theorem chainP575k18h18_177 : ChainAt false policyP575k18h18 18 18 51726 126282 135996 :=
  ChainAt.close (by decide +kernel : min 135996 (Maple.exteriorCost 51726) < 126282)

private theorem chainP575k18h18_159 : ChainAt false policyP575k18h18 18 18 79665 116568 135996 :=
  ChainAt.split (mid:=126282) (ChainAt.cons partP575k18h18_160 (ChainAt.cons partP575k18h18_161 (ChainAt.cons partP575k18h18_162 (ChainAt.cons partP575k18h18_163 (ChainAt.cons partP575k18h18_164 (ChainAt.cons partP575k18h18_165 (ChainAt.cons partP575k18h18_166 (ChainAt.cons partP575k18h18_167 (ChainAt.cons partP575k18h18_168 (chainP575k18h18_169)))))))))) (ChainAt.cons partP575k18h18_170 (ChainAt.cons partP575k18h18_171 (ChainAt.cons partP575k18h18_172 (ChainAt.cons partP575k18h18_173 (ChainAt.cons partP575k18h18_174 (ChainAt.cons partP575k18h18_175 (ChainAt.cons partP575k18h18_176 (chainP575k18h18_177))))))))

private theorem chainP575k18h18_156 : ChainAt false policyP575k18h18 18 18 80554 116568 135996 :=
  ChainAt.cons partP575k18h18_156 (ChainAt.cons partP575k18h18_157 (ChainAt.cons partP575k18h18_158 (chainP575k18h18_159)))

private theorem partP575k18h18_178 : entry false policyP575k18h18 18 18 86359 83564 5 881933 135996 155425 = true := by
  decide +kernel

private theorem partP575k18h18_179 : entry false policyP575k18h18 18 18 83564 81062 5 843867 135996 155425 = true := by
  decide +kernel

private theorem partP575k18h18_180 : entry false policyP575k18h18 18 18 81062 78901 5 807485 135996 155425 = true := by
  decide +kernel

private theorem partP575k18h18_181 : entry false policyP575k18h18 18 18 78901 76983 5 773929 135996 155425 = true := by
  decide +kernel

private theorem partP575k18h18_182 : entry false policyP575k18h18 18 18 76983 74906 5 742129 135996 155425 = true := by
  decide +kernel

private theorem partP575k18h18_183 : entry false policyP575k18h18 18 18 74906 72848 5 705047 135996 155425 = true := by
  decide +kernel

private theorem partP575k18h18_184 : entry false policyP575k18h18 18 18 72848 70746 5 664837 135996 155425 = true := by
  decide +kernel

private theorem partP575k18h18_185 : entry false policyP575k18h18 18 18 70746 67514 5 229770848708 135996 155425 = true := by
  decide +kernel

private theorem partP575k18h18_186 : entry false policyP575k18h18 18 18 67514 59861 5 242274775140 135996 155425 = true := by
  decide +kernel

private theorem chainP575k18h18_187 : ChainAt false policyP575k18h18 18 18 59861 135996 155425 :=
  ChainAt.close (by decide +kernel : min 155425 (Maple.exteriorCost 59861) < 135996)

private theorem chainP575k18h18_184 : ChainAt false policyP575k18h18 18 18 72848 135996 155425 :=
  ChainAt.cons partP575k18h18_184 (ChainAt.cons partP575k18h18_185 (ChainAt.cons partP575k18h18_186 (chainP575k18h18_187)))

private theorem chainP575k18h18_149 : ChainAt false policyP575k18h18 18 18 86359 116568 155425 :=
  ChainAt.split (mid:=135996) (ChainAt.cons partP575k18h18_150 (ChainAt.cons partP575k18h18_151 (ChainAt.cons partP575k18h18_152 (ChainAt.cons partP575k18h18_153 (ChainAt.cons partP575k18h18_154 (ChainAt.cons partP575k18h18_155 (chainP575k18h18_156))))))) (ChainAt.cons partP575k18h18_178 (ChainAt.cons partP575k18h18_179 (ChainAt.cons partP575k18h18_180 (ChainAt.cons partP575k18h18_181 (ChainAt.cons partP575k18h18_182 (ChainAt.cons partP575k18h18_183 (chainP575k18h18_184)))))))

private theorem chainP575k18h18_142 : ChainAt false policyP575k18h18 18 18 91052 116568 155425 :=
  ChainAt.cons partP575k18h18_142 (ChainAt.cons partP575k18h18_143 (ChainAt.cons partP575k18h18_144 (ChainAt.cons partP575k18h18_145 (ChainAt.cons partP575k18h18_146 (ChainAt.cons partP575k18h18_147 (ChainAt.cons partP575k18h18_148 (chainP575k18h18_149)))))))

private theorem chainP575k18h18_72 : ChainAt false policyP575k18h18 18 18 95928 77712 155425 :=
  ChainAt.split (mid:=116568) (ChainAt.cons partP575k18h18_73 (ChainAt.cons partP575k18h18_74 (chainP575k18h18_75))) (ChainAt.cons partP575k18h18_140 (ChainAt.cons partP575k18h18_141 (chainP575k18h18_142)))

private theorem chainP575k18h18_16 : ChainAt false policyP575k18h18 18 18 104764 0 155425 :=
  ChainAt.split (mid:=77712) (ChainAt.cons partP575k18h18_17 (ChainAt.cons partP575k18h18_18 (ChainAt.cons partP575k18h18_19 (ChainAt.cons partP575k18h18_20 (ChainAt.cons partP575k18h18_21 (ChainAt.cons partP575k18h18_22 (ChainAt.cons partP575k18h18_23 (chainP575k18h18_24)))))))) (ChainAt.cons partP575k18h18_65 (ChainAt.cons partP575k18h18_66 (ChainAt.cons partP575k18h18_67 (ChainAt.cons partP575k18h18_68 (ChainAt.cons partP575k18h18_69 (ChainAt.cons partP575k18h18_70 (ChainAt.cons partP575k18h18_71 (chainP575k18h18_72))))))))

private theorem chainP575k18h18_13 : ChainAt false policyP575k18h18 18 18 107514 0 155425 :=
  ChainAt.cons partP575k18h18_13 (ChainAt.cons partP575k18h18_14 (ChainAt.cons partP575k18h18_15 (chainP575k18h18_16)))

private theorem partP575k18h18_188 : entry false policyP575k18h18 18 18 131268 121024 4 1290843 155425 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_189 : entry false policyP575k18h18 18 18 121024 114389 4 1202963 155425 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_190 : entry false policyP575k18h18 18 18 114389 109409 5 1141073 155425 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_191 : entry false policyP575k18h18 18 18 109409 105203 5 1091389 155425 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_192 : entry false policyP575k18h18 18 18 105203 101268 5 1046807 155425 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_193 : entry false policyP575k18h18 18 18 101268 97777 5 1002487 155425 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_194 : entry false policyP575k18h18 18 18 97777 94295 5 960627 155425 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_195 : entry false policyP575k18h18 18 18 94295 90953 5 915983 155425 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_196 : entry false policyP575k18h18 18 18 90953 87355 5 869767 155425 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_197 : entry false policyP575k18h18 18 18 87355 83586 5 815269 155425 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_198 : entry false policyP575k18h18 18 18 83586 79034 5 750943 155425 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_199 : entry false policyP575k18h18 18 18 79034 73223 5 657541 155425 1000000 = true := by
  decide +kernel

private theorem partP575k18h18_200 : entry false policyP575k18h18 18 18 73223 63351 5 471829 155425 1000000 = true := by
  decide +kernel

private theorem chainP575k18h18_201 : ChainAt false policyP575k18h18 18 18 63351 155425 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 63351) < 155425)

private theorem chainP575k18h18_192 : ChainAt false policyP575k18h18 18 18 105203 155425 1000000 :=
  ChainAt.cons partP575k18h18_192 (ChainAt.cons partP575k18h18_193 (ChainAt.cons partP575k18h18_194 (ChainAt.cons partP575k18h18_195 (ChainAt.cons partP575k18h18_196 (ChainAt.cons partP575k18h18_197 (ChainAt.cons partP575k18h18_198 (ChainAt.cons partP575k18h18_199 (ChainAt.cons partP575k18h18_200 (chainP575k18h18_201)))))))))

private theorem chainP575k18h18_8 : ChainAt false policyP575k18h18 18 18 131268 0 1000000 :=
  ChainAt.split (mid:=155425) (ChainAt.cons partP575k18h18_9 (ChainAt.cons partP575k18h18_10 (ChainAt.cons partP575k18h18_11 (ChainAt.cons partP575k18h18_12 (chainP575k18h18_13))))) (ChainAt.cons partP575k18h18_188 (ChainAt.cons partP575k18h18_189 (ChainAt.cons partP575k18h18_190 (ChainAt.cons partP575k18h18_191 (chainP575k18h18_192)))))

private theorem coverP575k18h18 : Covers false policyP575k18h18 18 18 :=
  ChainAt.cons partP575k18h18_0 (ChainAt.cons partP575k18h18_1 (ChainAt.cons partP575k18h18_2 (ChainAt.cons partP575k18h18_3 (ChainAt.cons partP575k18h18_4 (ChainAt.cons partP575k18h18_5 (ChainAt.cons partP575k18h18_6 (ChainAt.cons partP575k18h18_7 (chainP575k18h18_8))))))))

theorem rangeP575k18h18 : Section false 575 578 18 18 :=
  section_of (p:=10368) (u:=99458) (P:=36316) coverP575k18h18 tollP575k18h18 gainP575k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
