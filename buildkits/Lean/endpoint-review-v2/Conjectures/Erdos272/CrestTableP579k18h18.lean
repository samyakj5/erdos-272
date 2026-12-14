module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 579 to 582, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP579k18h18 : Mid.Policy := ⟨579, 582, 8, 5, 10268, 99766, false⟩

private theorem gainP579k18h18 : WorstPoint.Gram.checkGain false 18 37249 579 4 = true := by
  decide +kernel

private theorem tollP579k18h18 : WorstPoint.crestToll policyP579k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP579k18h18_0 : entry false policyP579k18h18 18 18 254000 169590 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_1 : entry false policyP579k18h18 18 18 169590 148241 4 1650765 0 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_2 : entry false policyP579k18h18 18 18 148241 138091 4 1543595 0 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_3 : entry false policyP579k18h18 18 18 138091 132978 4 1489935 0 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_4 : entry false policyP579k18h18 18 18 132978 130223 4 1462157 0 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_5 : entry false policyP579k18h18 18 18 130223 128918 4 1446969 0 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_6 : entry false policyP579k18h18 18 18 128918 128358 4 1439719 0 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_7 : entry false policyP579k18h18 18 18 128358 128096 4 1436595 0 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_8 : entry false policyP579k18h18 18 18 128096 127792 4 1435133 0 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_10 : entry false policyP579k18h18 18 18 127792 119136 4 1433433 0 150418 = true := by
  decide +kernel

private theorem partP579k18h18_11 : entry false policyP579k18h18 18 18 119136 110773 4 1384155 0 150418 = true := by
  decide +kernel

private theorem partP579k18h18_12 : entry false policyP579k18h18 18 18 110773 106143 4 1334815 0 150418 = true := by
  decide +kernel

private theorem partP579k18h18_13 : entry false policyP579k18h18 18 18 106143 103542 5 1306695 0 150418 = true := by
  decide +kernel

private theorem partP579k18h18_14 : entry false policyP579k18h18 18 18 103542 102126 5 1290629 0 150418 = true := by
  decide +kernel

private theorem partP579k18h18_15 : entry false policyP579k18h18 18 18 102126 101241 5 1281799 0 150418 = true := by
  decide +kernel

private theorem partP579k18h18_16 : entry false policyP579k18h18 18 18 101241 100782 5 1276247 0 150418 = true := by
  decide +kernel

private theorem partP579k18h18_17 : entry false policyP579k18h18 18 18 100782 100512 5 1273359 0 150418 = true := by
  decide +kernel

private theorem partP579k18h18_18 : entry false policyP579k18h18 18 18 100512 100186 5 1271657 0 150418 = true := by
  decide +kernel

private theorem partP579k18h18_20 : entry false policyP579k18h18 18 18 100186 95781 5 1269599 0 75209 = true := by
  decide +kernel

private theorem partP579k18h18_21 : entry false policyP579k18h18 18 18 95781 93180 5 1241453 0 75209 = true := by
  decide +kernel

private theorem partP579k18h18_22 : entry false policyP579k18h18 18 18 93180 91687 5 1224527 0 75209 = true := by
  decide +kernel

private theorem partP579k18h18_23 : entry false policyP579k18h18 18 18 91687 90677 5 1214707 0 75209 = true := by
  decide +kernel

private theorem partP579k18h18_24 : entry false policyP579k18h18 18 18 90677 90133 5 1208017 0 75209 = true := by
  decide +kernel

private theorem partP579k18h18_25 : entry false policyP579k18h18 18 18 90133 89748 5 1204399 0 75209 = true := by
  decide +kernel

private theorem partP579k18h18_26 : entry false policyP579k18h18 18 18 89748 89528 5 1201831 0 75209 = true := by
  decide +kernel

private theorem partP579k18h18_28 : entry false policyP579k18h18 18 18 89528 86632 4 700103900462 0 37604 = true := by
  decide +kernel

private theorem partP579k18h18_29 : entry false policyP579k18h18 18 18 86632 82727 4 711921892764 0 37604 = true := by
  decide +kernel

private theorem partP579k18h18_30 : entry false policyP579k18h18 18 18 82727 77545 4 727967881970 0 37604 = true := by
  decide +kernel

private theorem partP579k18h18_31 : entry false policyP579k18h18 18 18 77545 70614 4 749471866858 0 37604 = true := by
  decide +kernel

private theorem partP579k18h18_32 : entry false policyP579k18h18 18 18 70614 61398 4 778613845054 0 37604 = true := by
  decide +kernel

private theorem partP579k18h18_33 : entry false policyP579k18h18 18 18 61398 49028 4 818075812730 0 37604 = true := by
  decide +kernel

private theorem partP579k18h18_34 : entry false policyP579k18h18 18 18 49028 32412 4 872407761608 0 37604 = true := by
  decide +kernel

private theorem partP579k18h18_35 : entry false policyP579k18h18 18 18 32412 6937 4 723644 0 37604 = true := by
  decide +kernel

private theorem partP579k18h18_36 : entry false policyP579k18h18 18 18 6937 0 2 336666 0 37604 = true := by
  decide +kernel

private theorem partP579k18h18_37 : entry false policyP579k18h18 18 18 89528 87568 5 1145149 37604 75209 = true := by
  decide +kernel

private theorem partP579k18h18_38 : entry false policyP579k18h18 18 18 87568 86379 5 1130343 37604 75209 = true := by
  decide +kernel

private theorem partP579k18h18_39 : entry false policyP579k18h18 18 18 86379 85617 5 1121259 37604 75209 = true := by
  decide +kernel

private theorem partP579k18h18_40 : entry false policyP579k18h18 18 18 85617 85125 5 1115395 37604 75209 = true := by
  decide +kernel

private theorem partP579k18h18_41 : entry false policyP579k18h18 18 18 85125 84738 5 1111591 37604 75209 = true := by
  decide +kernel

private theorem partP579k18h18_43 : entry false policyP579k18h18 18 18 84738 80048 4 577745686334 37604 56406 = true := by
  decide +kernel

private theorem partP579k18h18_44 : entry false policyP579k18h18 18 18 80048 73805 4 596701668188 37604 56406 = true := by
  decide +kernel

private theorem partP579k18h18_45 : entry false policyP579k18h18 18 18 73805 65431 4 622223642060 37604 56406 = true := by
  decide +kernel

private theorem partP579k18h18_46 : entry false policyP579k18h18 18 18 65431 54235 4 656993602730 37604 56406 = true := by
  decide +kernel

private theorem partP579k18h18_47 : entry false policyP579k18h18 18 18 54235 38996 4 704493539904 37604 56406 = true := by
  decide +kernel

private theorem partP579k18h18_48 : entry false policyP579k18h18 18 18 38996 17754 4 771163423258 37604 56406 = true := by
  decide +kernel

private theorem chainP579k18h18_49 : ChainAt false policyP579k18h18 18 18 17754 37604 56406 :=
  ChainAt.close (by decide +kernel : min 56406 (Maple.exteriorCost 17754) < 37604)

private theorem partP579k18h18_50 : entry false policyP579k18h18 18 18 84738 82287 4 507681581754 56406 75209 = true := by
  decide +kernel

private theorem partP579k18h18_51 : entry false policyP579k18h18 18 18 82287 79010 4 517467570844 56406 75209 = true := by
  decide +kernel

private theorem partP579k18h18_52 : entry false policyP579k18h18 18 18 79010 74663 4 530627555596 56406 75209 = true := by
  decide +kernel

private theorem partP579k18h18_53 : entry false policyP579k18h18 18 18 74663 68858 4 548219534074 56406 75209 = true := by
  decide +kernel

private theorem partP579k18h18_54 : entry false policyP579k18h18 18 18 68858 61143 4 571959502656 56406 75209 = true := by
  decide +kernel

private theorem partP579k18h18_55 : entry false policyP579k18h18 18 18 61143 50811 4 603967454978 56406 75209 = true := by
  decide +kernel

private theorem partP579k18h18_56 : entry false policyP579k18h18 18 18 50811 36609 4 647689375938 56406 75209 = true := by
  decide +kernel

private theorem partP579k18h18_57 : entry false policyP579k18h18 18 18 36609 14690 4 500018 56406 75209 = true := by
  decide +kernel

private theorem chainP579k18h18_58 : ChainAt false policyP579k18h18 18 18 14690 56406 75209 :=
  ChainAt.close (by decide +kernel : min 75209 (Maple.exteriorCost 14690) < 56406)

private theorem chainP579k18h18_57 : ChainAt false policyP579k18h18 18 18 36609 56406 75209 :=
  ChainAt.cons partP579k18h18_57 (chainP579k18h18_58)

private theorem chainP579k18h18_42 : ChainAt false policyP579k18h18 18 18 84738 37604 75209 :=
  ChainAt.split (mid:=56406) (ChainAt.cons partP579k18h18_43 (ChainAt.cons partP579k18h18_44 (ChainAt.cons partP579k18h18_45 (ChainAt.cons partP579k18h18_46 (ChainAt.cons partP579k18h18_47 (ChainAt.cons partP579k18h18_48 (chainP579k18h18_49))))))) (ChainAt.cons partP579k18h18_50 (ChainAt.cons partP579k18h18_51 (ChainAt.cons partP579k18h18_52 (ChainAt.cons partP579k18h18_53 (ChainAt.cons partP579k18h18_54 (ChainAt.cons partP579k18h18_55 (ChainAt.cons partP579k18h18_56 (chainP579k18h18_57))))))))

private theorem chainP579k18h18_27 : ChainAt false policyP579k18h18 18 18 89528 0 75209 :=
  ChainAt.split (mid:=37604) (ChainAt.cons partP579k18h18_28 (ChainAt.cons partP579k18h18_29 (ChainAt.cons partP579k18h18_30 (ChainAt.cons partP579k18h18_31 (ChainAt.cons partP579k18h18_32 (ChainAt.cons partP579k18h18_33 (ChainAt.cons partP579k18h18_34 (ChainAt.cons partP579k18h18_35 (ChainAt.endAt partP579k18h18_36))))))))) (ChainAt.cons partP579k18h18_37 (ChainAt.cons partP579k18h18_38 (ChainAt.cons partP579k18h18_39 (ChainAt.cons partP579k18h18_40 (ChainAt.cons partP579k18h18_41 (chainP579k18h18_42))))))

private theorem partP579k18h18_59 : entry false policyP579k18h18 18 18 100186 96972 5 1165825 75209 150418 = true := by
  decide +kernel

private theorem partP579k18h18_60 : entry false policyP579k18h18 18 18 96972 94930 5 1140087 75209 150418 = true := by
  decide +kernel

private theorem partP579k18h18_61 : entry false policyP579k18h18 18 18 94930 93573 5 1123381 75209 150418 = true := by
  decide +kernel

private theorem partP579k18h18_62 : entry false policyP579k18h18 18 18 93573 92766 5 1112117 75209 150418 = true := by
  decide +kernel

private theorem partP579k18h18_63 : entry false policyP579k18h18 18 18 92766 92046 5 1105355 75209 150418 = true := by
  decide +kernel

private theorem partP579k18h18_64 : entry false policyP579k18h18 18 18 92046 91617 5 1099281 75209 150418 = true := by
  decide +kernel

private theorem partP579k18h18_65 : entry false policyP579k18h18 18 18 91617 91290 5 1095645 75209 150418 = true := by
  decide +kernel

private theorem partP579k18h18_67 : entry false policyP579k18h18 18 18 91290 88922 5 1092863 75209 112813 = true := by
  decide +kernel

private theorem partP579k18h18_68 : entry false policyP579k18h18 18 18 88922 87406 5 1072465 75209 112813 = true := by
  decide +kernel

private theorem partP579k18h18_69 : entry false policyP579k18h18 18 18 87406 86463 5 1059165 75209 112813 = true := by
  decide +kernel

private theorem partP579k18h18_70 : entry false policyP579k18h18 18 18 86463 85754 5 1050793 75209 112813 = true := by
  decide +kernel

private theorem partP579k18h18_71 : entry false policyP579k18h18 18 18 85754 85319 5 1044445 75209 112813 = true := by
  decide +kernel

private theorem partP579k18h18_72 : entry false policyP579k18h18 18 18 85319 84902 5 1040529 75209 112813 = true := by
  decide +kernel

private theorem partP579k18h18_73 : entry false policyP579k18h18 18 18 84902 84662 5 1036759 75209 112813 = true := by
  decide +kernel

private theorem partP579k18h18_75 : entry false policyP579k18h18 18 18 84662 83067 5 1034581 75209 94011 = true := by
  decide +kernel

private theorem partP579k18h18_76 : entry false policyP579k18h18 18 18 83067 82005 5 1019971 75209 94011 = true := by
  decide +kernel

private theorem partP579k18h18_77 : entry false policyP579k18h18 18 18 82005 80740 4 449011459112 75209 94011 = true := by
  decide +kernel

private theorem partP579k18h18_78 : entry false policyP579k18h18 18 18 80740 79083 4 454033452232 75209 94011 = true := by
  decide +kernel

private theorem partP579k18h18_79 : entry false policyP579k18h18 18 18 79083 76846 4 460633442982 75209 94011 = true := by
  decide +kernel

private theorem partP579k18h18_80 : entry false policyP579k18h18 18 18 76846 73925 4 469577430034 75209 94011 = true := by
  decide +kernel

private theorem partP579k18h18_81 : entry false policyP579k18h18 18 18 73925 70039 4 481315412258 75209 94011 = true := by
  decide +kernel

private theorem partP579k18h18_82 : entry false policyP579k18h18 18 18 70039 64848 4 497041386888 75209 94011 = true := by
  decide +kernel

private theorem partP579k18h18_83 : entry false policyP579k18h18 18 18 64848 57909 4 518245349316 75209 94011 = true := by
  decide +kernel

private theorem partP579k18h18_84 : entry false policyP579k18h18 18 18 57909 48422 4 546955290372 75209 94011 = true := by
  decide +kernel

private theorem partP579k18h18_85 : entry false policyP579k18h18 18 18 48422 34935 4 596316 75209 94011 = true := by
  decide +kernel

private theorem chainP579k18h18_86 : ChainAt false policyP579k18h18 18 18 34935 75209 94011 :=
  ChainAt.close (by decide +kernel : min 94011 (Maple.exteriorCost 34935) < 75209)

private theorem chainP579k18h18_80 : ChainAt false policyP579k18h18 18 18 76846 75209 94011 :=
  ChainAt.cons partP579k18h18_80 (ChainAt.cons partP579k18h18_81 (ChainAt.cons partP579k18h18_82 (ChainAt.cons partP579k18h18_83 (ChainAt.cons partP579k18h18_84 (ChainAt.cons partP579k18h18_85 (chainP579k18h18_86))))))

private theorem partP579k18h18_87 : entry false policyP579k18h18 18 18 84662 82723 5 990193 94011 112813 = true := by
  decide +kernel

private theorem partP579k18h18_88 : entry false policyP579k18h18 18 18 82723 81353 5 970529 94011 112813 = true := by
  decide +kernel

private theorem partP579k18h18_89 : entry false policyP579k18h18 18 18 81353 80383 5 956329 94011 112813 = true := by
  decide +kernel

private theorem partP579k18h18_90 : entry false policyP579k18h18 18 18 80383 79744 5 946115 94011 112813 = true := by
  decide +kernel

private theorem partP579k18h18_91 : entry false policyP579k18h18 18 18 79744 79198 5 939309 94011 112813 = true := by
  decide +kernel

private theorem partP579k18h18_92 : entry false policyP579k18h18 18 18 79198 78804 5 933445 94011 112813 = true := by
  decide +kernel

private theorem partP579k18h18_93 : entry false policyP579k18h18 18 18 78804 78382 4 392615321798 94011 112813 = true := by
  decide +kernel

private theorem partP579k18h18_94 : entry false policyP579k18h18 18 18 78382 77835 4 394285318876 94011 112813 = true := by
  decide +kernel

private theorem partP579k18h18_95 : entry false policyP579k18h18 18 18 77835 77108 4 396451315048 94011 112813 = true := by
  decide +kernel

private theorem partP579k18h18_96 : entry false policyP579k18h18 18 18 77108 76124 4 399333309886 94011 112813 = true := by
  decide +kernel

private theorem partP579k18h18_97 : entry false policyP579k18h18 18 18 76124 74823 4 403241302762 94011 112813 = true := by
  decide +kernel

private theorem partP579k18h18_98 : entry false policyP579k18h18 18 18 74823 73068 4 408417293082 94011 112813 = true := by
  decide +kernel

private theorem partP579k18h18_99 : entry false policyP579k18h18 18 18 73068 70722 4 415423279526 94011 112813 = true := by
  decide +kernel

private theorem partP579k18h18_100 : entry false policyP579k18h18 18 18 70722 67547 4 424827260422 94011 112813 = true := by
  decide +kernel

private theorem partP579k18h18_101 : entry false policyP579k18h18 18 18 67547 63252 4 437625232494 94011 112813 = true := by
  decide +kernel

private theorem partP579k18h18_102 : entry false policyP579k18h18 18 18 63252 57351 4 455069190012 94011 112813 = true := by
  decide +kernel

private theorem partP579k18h18_103 : entry false policyP579k18h18 18 18 57351 48601 5 437333077062 94011 112813 = true := by
  decide +kernel

private theorem partP579k18h18_104 : entry false policyP579k18h18 18 18 48601 31074 5 473032911304 94011 112813 = true := by
  decide +kernel

private theorem chainP579k18h18_105 : ChainAt false policyP579k18h18 18 18 31074 94011 112813 :=
  ChainAt.close (by decide +kernel : min 112813 (Maple.exteriorCost 31074) < 94011)

private theorem chainP579k18h18_92 : ChainAt false policyP579k18h18 18 18 79198 94011 112813 :=
  ChainAt.cons partP579k18h18_92 (ChainAt.cons partP579k18h18_93 (ChainAt.cons partP579k18h18_94 (ChainAt.cons partP579k18h18_95 (ChainAt.cons partP579k18h18_96 (ChainAt.cons partP579k18h18_97 (ChainAt.cons partP579k18h18_98 (ChainAt.cons partP579k18h18_99 (ChainAt.cons partP579k18h18_100 (ChainAt.cons partP579k18h18_101 (ChainAt.cons partP579k18h18_102 (ChainAt.cons partP579k18h18_103 (ChainAt.cons partP579k18h18_104 (chainP579k18h18_105)))))))))))))

private theorem chainP579k18h18_74 : ChainAt false policyP579k18h18 18 18 84662 75209 112813 :=
  ChainAt.split (mid:=94011) (ChainAt.cons partP579k18h18_75 (ChainAt.cons partP579k18h18_76 (ChainAt.cons partP579k18h18_77 (ChainAt.cons partP579k18h18_78 (ChainAt.cons partP579k18h18_79 (chainP579k18h18_80)))))) (ChainAt.cons partP579k18h18_87 (ChainAt.cons partP579k18h18_88 (ChainAt.cons partP579k18h18_89 (ChainAt.cons partP579k18h18_90 (ChainAt.cons partP579k18h18_91 (chainP579k18h18_92))))))

private theorem partP579k18h18_106 : entry false policyP579k18h18 18 18 91290 88393 5 1009551 112813 150418 = true := by
  decide +kernel

private theorem partP579k18h18_107 : entry false policyP579k18h18 18 18 88393 86373 5 979265 112813 150418 = true := by
  decide +kernel

private theorem partP579k18h18_108 : entry false policyP579k18h18 18 18 86373 84883 5 957403 112813 150418 = true := by
  decide +kernel

private theorem partP579k18h18_109 : entry false policyP579k18h18 18 18 84883 83591 5 940847 112813 150418 = true := by
  decide +kernel

private theorem partP579k18h18_110 : entry false policyP579k18h18 18 18 83591 82644 5 926173 112813 150418 = true := by
  decide +kernel

private theorem partP579k18h18_111 : entry false policyP579k18h18 18 18 82644 81886 5 915219 112813 150418 = true := by
  decide +kernel

private theorem partP579k18h18_112 : entry false policyP579k18h18 18 18 81886 81305 5 906323 112813 150418 = true := by
  decide +kernel

private theorem partP579k18h18_113 : entry false policyP579k18h18 18 18 81305 80905 5 899423 112813 150418 = true := by
  decide +kernel

private theorem partP579k18h18_114 : entry false policyP579k18h18 18 18 80905 80586 5 894633 112813 150418 = true := by
  decide +kernel

private theorem partP579k18h18_115 : entry false policyP579k18h18 18 18 80586 80340 5 890787 112813 150418 = true := by
  decide +kernel

private theorem partP579k18h18_117 : entry false policyP579k18h18 18 18 80340 78792 5 887805 112813 131615 = true := by
  decide +kernel

private theorem partP579k18h18_118 : entry false policyP579k18h18 18 18 78792 77592 5 868727 112813 131615 = true := by
  decide +kernel

private theorem partP579k18h18_119 : entry false policyP579k18h18 18 18 77592 76493 5 853537 112813 131615 = true := by
  decide +kernel

private theorem partP579k18h18_120 : entry false policyP579k18h18 18 18 76493 75630 5 839295 112813 131615 = true := by
  decide +kernel

private theorem partP579k18h18_121 : entry false policyP579k18h18 18 18 75630 74941 5 827873 112813 131615 = true := by
  decide +kernel

private theorem partP579k18h18_122 : entry false policyP579k18h18 18 18 74941 74402 5 818595 112813 131615 = true := by
  decide +kernel

private theorem partP579k18h18_123 : entry false policyP579k18h18 18 18 74402 73776 5 301191112422 112813 131615 = true := by
  decide +kernel

private theorem partP579k18h18_124 : entry false policyP579k18h18 18 18 73776 72927 5 303617106180 112813 131615 = true := by
  decide +kernel

private theorem partP579k18h18_125 : entry false policyP579k18h18 18 18 72927 71718 5 306913097508 112813 131615 = true := by
  decide +kernel

private theorem partP579k18h18_126 : entry false policyP579k18h18 18 18 71718 69941 5 311617084712 112813 131615 = true := by
  decide +kernel

private theorem partP579k18h18_127 : entry false policyP579k18h18 18 18 69941 67389 5 318549064850 112813 131615 = true := by
  decide +kernel

private theorem partP579k18h18_128 : entry false policyP579k18h18 18 18 67389 63608 5 328545033734 112813 131615 = true := by
  decide +kernel

private theorem partP579k18h18_129 : entry false policyP579k18h18 18 18 63608 57816 5 343446980174 112813 131615 = true := by
  decide +kernel

private theorem partP579k18h18_130 : entry false policyP579k18h18 18 18 57816 45713 5 366488866658 112813 131615 = true := by
  decide +kernel

private theorem chainP579k18h18_131 : ChainAt false policyP579k18h18 18 18 45713 112813 131615 :=
  ChainAt.close (by decide +kernel : min 131615 (Maple.exteriorCost 45713) < 112813)

private theorem chainP579k18h18_119 : ChainAt false policyP579k18h18 18 18 77592 112813 131615 :=
  ChainAt.cons partP579k18h18_119 (ChainAt.cons partP579k18h18_120 (ChainAt.cons partP579k18h18_121 (ChainAt.cons partP579k18h18_122 (ChainAt.cons partP579k18h18_123 (ChainAt.cons partP579k18h18_124 (ChainAt.cons partP579k18h18_125 (ChainAt.cons partP579k18h18_126 (ChainAt.cons partP579k18h18_127 (ChainAt.cons partP579k18h18_128 (ChainAt.cons partP579k18h18_129 (ChainAt.cons partP579k18h18_130 (chainP579k18h18_131))))))))))))

private theorem partP579k18h18_132 : entry false policyP579k18h18 18 18 80340 77347 5 816115 131615 150418 = true := by
  decide +kernel

private theorem partP579k18h18_133 : entry false policyP579k18h18 18 18 77347 74500 5 770649 131615 150418 = true := by
  decide +kernel

private theorem partP579k18h18_134 : entry false policyP579k18h18 18 18 74500 71786 5 723217 131615 150418 = true := by
  decide +kernel

private theorem partP579k18h18_135 : entry false policyP579k18h18 18 18 71786 69015 5 672877 131615 150418 = true := by
  decide +kernel

private theorem partP579k18h18_136 : entry false policyP579k18h18 18 18 69015 64831 5 254162868192 131615 150418 = true := by
  decide +kernel

private theorem partP579k18h18_137 : entry false policyP579k18h18 18 18 64831 54810 5 270464768864 131615 150418 = true := by
  decide +kernel

private theorem chainP579k18h18_138 : ChainAt false policyP579k18h18 18 18 54810 131615 150418 :=
  ChainAt.close (by decide +kernel : min 150418 (Maple.exteriorCost 54810) < 131615)

private theorem chainP579k18h18_134 : ChainAt false policyP579k18h18 18 18 74500 131615 150418 :=
  ChainAt.cons partP579k18h18_134 (ChainAt.cons partP579k18h18_135 (ChainAt.cons partP579k18h18_136 (ChainAt.cons partP579k18h18_137 (chainP579k18h18_138))))

private theorem chainP579k18h18_116 : ChainAt false policyP579k18h18 18 18 80340 112813 150418 :=
  ChainAt.split (mid:=131615) (ChainAt.cons partP579k18h18_117 (ChainAt.cons partP579k18h18_118 (chainP579k18h18_119))) (ChainAt.cons partP579k18h18_132 (ChainAt.cons partP579k18h18_133 (chainP579k18h18_134)))

private theorem chainP579k18h18_66 : ChainAt false policyP579k18h18 18 18 91290 75209 150418 :=
  ChainAt.split (mid:=112813) (ChainAt.cons partP579k18h18_67 (ChainAt.cons partP579k18h18_68 (ChainAt.cons partP579k18h18_69 (ChainAt.cons partP579k18h18_70 (ChainAt.cons partP579k18h18_71 (ChainAt.cons partP579k18h18_72 (ChainAt.cons partP579k18h18_73 (chainP579k18h18_74)))))))) (ChainAt.cons partP579k18h18_106 (ChainAt.cons partP579k18h18_107 (ChainAt.cons partP579k18h18_108 (ChainAt.cons partP579k18h18_109 (ChainAt.cons partP579k18h18_110 (ChainAt.cons partP579k18h18_111 (ChainAt.cons partP579k18h18_112 (ChainAt.cons partP579k18h18_113 (ChainAt.cons partP579k18h18_114 (ChainAt.cons partP579k18h18_115 (chainP579k18h18_116)))))))))))

private theorem chainP579k18h18_19 : ChainAt false policyP579k18h18 18 18 100186 0 150418 :=
  ChainAt.split (mid:=75209) (ChainAt.cons partP579k18h18_20 (ChainAt.cons partP579k18h18_21 (ChainAt.cons partP579k18h18_22 (ChainAt.cons partP579k18h18_23 (ChainAt.cons partP579k18h18_24 (ChainAt.cons partP579k18h18_25 (ChainAt.cons partP579k18h18_26 (chainP579k18h18_27)))))))) (ChainAt.cons partP579k18h18_59 (ChainAt.cons partP579k18h18_60 (ChainAt.cons partP579k18h18_61 (ChainAt.cons partP579k18h18_62 (ChainAt.cons partP579k18h18_63 (ChainAt.cons partP579k18h18_64 (ChainAt.cons partP579k18h18_65 (chainP579k18h18_66))))))))

private theorem chainP579k18h18_13 : ChainAt false policyP579k18h18 18 18 106143 0 150418 :=
  ChainAt.cons partP579k18h18_13 (ChainAt.cons partP579k18h18_14 (ChainAt.cons partP579k18h18_15 (ChainAt.cons partP579k18h18_16 (ChainAt.cons partP579k18h18_17 (ChainAt.cons partP579k18h18_18 (chainP579k18h18_19))))))

private theorem partP579k18h18_139 : entry false policyP579k18h18 18 18 127792 117311 4 1269661 150418 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_140 : entry false policyP579k18h18 18 18 117311 110486 4 1178495 150418 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_141 : entry false policyP579k18h18 18 18 110486 105100 5 1113629 150418 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_142 : entry false policyP579k18h18 18 18 105100 100205 5 1058509 150418 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_143 : entry false policyP579k18h18 18 18 100205 95740 5 1004661 150418 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_144 : entry false policyP579k18h18 18 18 95740 91556 5 951649 150418 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_145 : entry false policyP579k18h18 18 18 91556 87386 5 897689 150418 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_146 : entry false policyP579k18h18 18 18 87386 83183 5 838515 150418 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_147 : entry false policyP579k18h18 18 18 83183 78339 5 771345 150418 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_148 : entry false policyP579k18h18 18 18 78339 72489 5 679291 150418 1000000 = true := by
  decide +kernel

private theorem partP579k18h18_149 : entry false policyP579k18h18 18 18 72489 63550 5 521103 150418 1000000 = true := by
  decide +kernel

private theorem chainP579k18h18_150 : ChainAt false policyP579k18h18 18 18 63550 150418 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 63550) < 150418)

private theorem chainP579k18h18_142 : ChainAt false policyP579k18h18 18 18 105100 150418 1000000 :=
  ChainAt.cons partP579k18h18_142 (ChainAt.cons partP579k18h18_143 (ChainAt.cons partP579k18h18_144 (ChainAt.cons partP579k18h18_145 (ChainAt.cons partP579k18h18_146 (ChainAt.cons partP579k18h18_147 (ChainAt.cons partP579k18h18_148 (ChainAt.cons partP579k18h18_149 (chainP579k18h18_150))))))))

private theorem chainP579k18h18_9 : ChainAt false policyP579k18h18 18 18 127792 0 1000000 :=
  ChainAt.split (mid:=150418) (ChainAt.cons partP579k18h18_10 (ChainAt.cons partP579k18h18_11 (ChainAt.cons partP579k18h18_12 (chainP579k18h18_13)))) (ChainAt.cons partP579k18h18_139 (ChainAt.cons partP579k18h18_140 (ChainAt.cons partP579k18h18_141 (chainP579k18h18_142))))

private theorem coverP579k18h18 : Covers false policyP579k18h18 18 18 :=
  ChainAt.cons partP579k18h18_0 (ChainAt.cons partP579k18h18_1 (ChainAt.cons partP579k18h18_2 (ChainAt.cons partP579k18h18_3 (ChainAt.cons partP579k18h18_4 (ChainAt.cons partP579k18h18_5 (ChainAt.cons partP579k18h18_6 (ChainAt.cons partP579k18h18_7 (ChainAt.cons partP579k18h18_8 (chainP579k18h18_9)))))))))

theorem rangeP579k18h18 : Section false 579 582 18 18 :=
  section_of (p:=10268) (u:=99766) (P:=37249) coverP579k18h18 tollP579k18h18 gainP579k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
