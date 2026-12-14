module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 597 to 603, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP597k17h17 : Mid.Policy := ⟨597, 603, 8, 5, 9822, 98332, false⟩

private theorem gainP597k17h17 : WorstPoint.Gram.checkGain false 17 34946 597 7 = true := by
  decide +kernel

private theorem tollP597k17h17 : WorstPoint.crestToll policyP597k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP597k17h17_0 : entry false policyP597k17h17 17 17 254000 161191 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_1 : entry false policyP597k17h17 17 17 161191 136247 4 1609455 0 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_2 : entry false policyP597k17h17 17 17 136247 122899 4 1479979 0 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_3 : entry false policyP597k17h17 17 17 122899 110476 4 1405791 0 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_4 : entry false policyP597k17h17 17 17 110476 100638 4 1333029 0 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_5 : entry false policyP597k17h17 17 17 100638 93992 4 1272451 0 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_6 : entry false policyP597k17h17 17 17 93992 89732 4 1229837 0 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_7 : entry false policyP597k17h17 17 17 89732 86936 4 1201725 0 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_8 : entry false policyP597k17h17 17 17 86936 85110 4 1182909 0 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_9 : entry false policyP597k17h17 17 17 85110 83932 4 1170457 0 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_10 : entry false policyP597k17h17 17 17 83932 82908 4 1162353 0 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_11 : entry false policyP597k17h17 17 17 82908 82267 4 1155261 0 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_12 : entry false policyP597k17h17 17 17 82267 81821 4 1150801 0 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_13 : entry false policyP597k17h17 17 17 81821 81569 4 1147687 0 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_15 : entry false policyP597k17h17 17 17 81569 76586 4 1145923 0 89597 = true := by
  decide +kernel

private theorem partP597k17h17_16 : entry false policyP597k17h17 17 17 76586 74088 4 1110479 0 89597 = true := by
  decide +kernel

private theorem partP597k17h17_17 : entry false policyP597k17h17 17 17 74088 72813 4 1092277 0 89597 = true := by
  decide +kernel

private theorem partP597k17h17_18 : entry false policyP597k17h17 17 17 72813 72083 4 1082867 0 89597 = true := by
  decide +kernel

private theorem partP597k17h17_19 : entry false policyP597k17h17 17 17 72083 71731 4 1077443 0 89597 = true := by
  decide +kernel

private theorem partP597k17h17_21 : entry false policyP597k17h17 17 17 71731 69068 4 1074817 0 44798 = true := by
  decide +kernel

private theorem partP597k17h17_22 : entry false policyP597k17h17 17 17 69068 67720 4 1054743 0 44798 = true := by
  decide +kernel

private theorem partP597k17h17_23 : entry false policyP597k17h17 17 17 67720 66978 4 1044435 0 44798 = true := by
  decide +kernel

private theorem partP597k17h17_24 : entry false policyP597k17h17 17 17 66978 66601 4 1038717 0 44798 = true := by
  decide +kernel

private theorem partP597k17h17_26 : entry false policyP597k17h17 17 17 66601 65015 4 1035799 0 22399 = true := by
  decide +kernel

private theorem partP597k17h17_27 : entry false policyP597k17h17 17 17 65015 63257 4 810159833590 0 22399 = true := by
  decide +kernel

private theorem partP597k17h17_28 : entry false policyP597k17h17 17 17 63257 60614 4 817751827298 0 22399 = true := by
  decide +kernel

private theorem partP597k17h17_29 : entry false policyP597k17h17 17 17 60614 56554 4 829223817530 0 22399 = true := by
  decide +kernel

private theorem partP597k17h17_30 : entry false policyP597k17h17 17 17 56554 50373 4 846985801738 0 22399 = true := by
  decide +kernel

private theorem partP597k17h17_31 : entry false policyP597k17h17 17 17 50373 40859 4 874365775632 0 22399 = true := by
  decide +kernel

private theorem partP597k17h17_32 : entry false policyP597k17h17 17 17 40859 25947 4 917347729402 0 22399 = true := by
  decide +kernel

private theorem partP597k17h17_33 : entry false policyP597k17h17 17 17 25947 681 4 647834 0 22399 = true := by
  decide +kernel

private theorem partP597k17h17_34 : entry false policyP597k17h17 17 17 681 0 2 107894 0 22399 = true := by
  decide +kernel

private theorem chainP597k17h17_27 : ChainAt false policyP597k17h17 17 17 65015 0 22399 :=
  ChainAt.cons partP597k17h17_27 (ChainAt.cons partP597k17h17_28 (ChainAt.cons partP597k17h17_29 (ChainAt.cons partP597k17h17_30 (ChainAt.cons partP597k17h17_31 (ChainAt.cons partP597k17h17_32 (ChainAt.cons partP597k17h17_33 (ChainAt.endAt partP597k17h17_34)))))))

private theorem partP597k17h17_35 : entry false policyP597k17h17 17 17 66601 65392 4 990877 22399 44798 = true := by
  decide +kernel

private theorem partP597k17h17_36 : entry false policyP597k17h17 17 17 65392 64741 4 980559 22399 44798 = true := by
  decide +kernel

private theorem partP597k17h17_37 : entry false policyP597k17h17 17 17 64741 64368 4 974955 22399 44798 = true := by
  decide +kernel

private theorem partP597k17h17_38 : entry false policyP597k17h17 17 17 64368 63900 4 726855698582 22399 44798 = true := by
  decide +kernel

private theorem partP597k17h17_39 : entry false policyP597k17h17 17 17 63900 63228 4 728849696512 22399 44798 = true := by
  decide +kernel

private theorem partP597k17h17_40 : entry false policyP597k17h17 17 17 63228 62225 4 731713693510 22399 44798 = true := by
  decide +kernel

private theorem partP597k17h17_41 : entry false policyP597k17h17 17 17 62225 60713 4 735997688968 22399 44798 = true := by
  decide +kernel

private theorem partP597k17h17_42 : entry false policyP597k17h17 17 17 60713 58391 4 742473681972 22399 44798 = true := by
  decide +kernel

private theorem partP597k17h17_43 : entry false policyP597k17h17 17 17 58391 54873 4 752463670870 22399 44798 = true := by
  decide +kernel

private theorem partP597k17h17_44 : entry false policyP597k17h17 17 17 54873 49557 4 767703653138 22399 44798 = true := by
  decide +kernel

private theorem partP597k17h17_45 : entry false policyP597k17h17 17 17 49557 41433 4 790971623962 22399 44798 = true := by
  decide +kernel

private theorem partP597k17h17_46 : entry false policyP597k17h17 17 17 41433 28896 4 827121572382 22399 44798 = true := by
  decide +kernel

private theorem partP597k17h17_47 : entry false policyP597k17h17 17 17 28896 6428 4 582304 22399 44798 = true := by
  decide +kernel

private theorem chainP597k17h17_48 : ChainAt false policyP597k17h17 17 17 6428 22399 44798 :=
  ChainAt.close (by decide +kernel : min 44798 (Maple.exteriorCost 6428) < 22399)

private theorem chainP597k17h17_36 : ChainAt false policyP597k17h17 17 17 65392 22399 44798 :=
  ChainAt.cons partP597k17h17_36 (ChainAt.cons partP597k17h17_37 (ChainAt.cons partP597k17h17_38 (ChainAt.cons partP597k17h17_39 (ChainAt.cons partP597k17h17_40 (ChainAt.cons partP597k17h17_41 (ChainAt.cons partP597k17h17_42 (ChainAt.cons partP597k17h17_43 (ChainAt.cons partP597k17h17_44 (ChainAt.cons partP597k17h17_45 (ChainAt.cons partP597k17h17_46 (ChainAt.cons partP597k17h17_47 (chainP597k17h17_48))))))))))))

private theorem chainP597k17h17_25 : ChainAt false policyP597k17h17 17 17 66601 0 44798 :=
  ChainAt.split (mid:=22399) (ChainAt.cons partP597k17h17_26 (chainP597k17h17_27)) (ChainAt.cons partP597k17h17_35 (chainP597k17h17_36))

private theorem partP597k17h17_49 : entry false policyP597k17h17 17 17 71731 69690 4 986047 44798 89597 = true := by
  decide +kernel

private theorem partP597k17h17_50 : entry false policyP597k17h17 17 17 69690 68614 4 967569 44798 89597 = true := by
  decide +kernel

private theorem partP597k17h17_51 : entry false policyP597k17h17 17 17 68614 68001 4 957669 44798 89597 = true := by
  decide +kernel

private theorem partP597k17h17_52 : entry false policyP597k17h17 17 17 68001 67684 4 951979 44798 89597 = true := by
  decide +kernel

private theorem partP597k17h17_54 : entry false policyP597k17h17 17 17 67684 66139 4 949021 44798 67197 = true := by
  decide +kernel

private theorem partP597k17h17_55 : entry false policyP597k17h17 17 17 66139 65280 4 934457 44798 67197 = true := by
  decide +kernel

private theorem partP597k17h17_56 : entry false policyP597k17h17 17 17 65280 64757 4 926249 44798 67197 = true := by
  decide +kernel

private theorem partP597k17h17_57 : entry false policyP597k17h17 17 17 64757 64481 4 921211 44798 67197 = true := by
  decide +kernel

private theorem partP597k17h17_59 : entry false policyP597k17h17 17 17 64481 62842 4 641237559776 44798 55997 = true := by
  decide +kernel

private theorem partP597k17h17_60 : entry false policyP597k17h17 17 17 62842 60360 4 648129550628 44798 55997 = true := by
  decide +kernel

private theorem partP597k17h17_61 : entry false policyP597k17h17 17 17 60360 56500 4 658615536198 44798 55997 = true := by
  decide +kernel

private theorem partP597k17h17_62 : entry false policyP597k17h17 17 17 56500 50577 4 675037512216 44798 55997 = true := by
  decide +kernel

private theorem partP597k17h17_63 : entry false policyP597k17h17 17 17 50577 41280 4 700519471028 44798 55997 = true := by
  decide +kernel

private theorem partP597k17h17_64 : entry false policyP597k17h17 17 17 41280 26436 4 741243391236 44798 55997 = true := by
  decide +kernel

private theorem partP597k17h17_65 : entry false policyP597k17h17 17 17 26436 0 4 362586 44798 55997 = true := by
  decide +kernel

private theorem partP597k17h17_66 : entry false policyP597k17h17 17 17 64481 62961 5 887687 55997 67197 = true := by
  decide +kernel

private theorem partP597k17h17_67 : entry false policyP597k17h17 17 17 62961 61252 4 605363477136 55997 67197 = true := by
  decide +kernel

private theorem partP597k17h17_68 : entry false policyP597k17h17 17 17 61252 58596 4 612527466000 55997 67197 = true := by
  decide +kernel

private theorem partP597k17h17_69 : entry false policyP597k17h17 17 17 58596 54502 4 623715447812 55997 67197 = true := by
  decide +kernel

private theorem partP597k17h17_70 : entry false policyP597k17h17 17 17 54502 48091 4 641091417352 55997 67197 = true := by
  decide +kernel

private theorem partP597k17h17_71 : entry false policyP597k17h17 17 17 48091 37962 4 668629362080 55997 67197 = true := by
  decide +kernel

private theorem partP597k17h17_72 : entry false policyP597k17h17 17 17 37962 21138 4 712991243174 55997 67197 = true := by
  decide +kernel

private theorem chainP597k17h17_73 : ChainAt false policyP597k17h17 17 17 21138 55997 67197 :=
  ChainAt.close (by decide +kernel : min 67197 (Maple.exteriorCost 21138) < 55997)

private theorem chainP597k17h17_58 : ChainAt false policyP597k17h17 17 17 64481 44798 67197 :=
  ChainAt.split (mid:=55997) (ChainAt.cons partP597k17h17_59 (ChainAt.cons partP597k17h17_60 (ChainAt.cons partP597k17h17_61 (ChainAt.cons partP597k17h17_62 (ChainAt.cons partP597k17h17_63 (ChainAt.cons partP597k17h17_64 (ChainAt.endAt partP597k17h17_65))))))) (ChainAt.cons partP597k17h17_66 (ChainAt.cons partP597k17h17_67 (ChainAt.cons partP597k17h17_68 (ChainAt.cons partP597k17h17_69 (ChainAt.cons partP597k17h17_70 (ChainAt.cons partP597k17h17_71 (ChainAt.cons partP597k17h17_72 (chainP597k17h17_73))))))))

private theorem chainP597k17h17_55 : ChainAt false policyP597k17h17 17 17 66139 44798 67197 :=
  ChainAt.cons partP597k17h17_55 (ChainAt.cons partP597k17h17_56 (ChainAt.cons partP597k17h17_57 (chainP597k17h17_58)))

private theorem partP597k17h17_74 : entry false policyP597k17h17 17 17 67684 65955 4 888525 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_75 : entry false policyP597k17h17 17 17 65955 64747 5 869867 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_76 : entry false policyP597k17h17 17 17 64747 63661 5 856543 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_77 : entry false policyP597k17h17 17 17 63661 62818 5 844349 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_78 : entry false policyP597k17h17 17 17 62818 62151 5 834737 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_79 : entry false policyP597k17h17 17 17 62151 61462 5 827037 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_80 : entry false policyP597k17h17 17 17 61462 60809 5 818991 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_81 : entry false policyP597k17h17 17 17 60809 60266 5 811277 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_82 : entry false policyP597k17h17 17 17 60266 59785 5 804795 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_83 : entry false policyP597k17h17 17 17 59785 59427 5 799001 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_84 : entry false policyP597k17h17 17 17 59427 59149 5 794653 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_85 : entry false policyP597k17h17 17 17 59149 58885 5 791259 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_86 : entry false policyP597k17h17 17 17 58885 58637 5 788019 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_87 : entry false policyP597k17h17 17 17 58637 58267 4 581383366340 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_88 : entry false policyP597k17h17 17 17 58267 57655 4 582937363304 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_89 : entry false policyP597k17h17 17 17 57655 56750 4 585509358208 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_90 : entry false policyP597k17h17 17 17 56750 55377 4 589319350510 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_91 : entry false policyP597k17h17 17 17 55377 53196 4 595115338426 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_92 : entry false policyP597k17h17 17 17 53196 49780 4 604357318128 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_93 : entry false policyP597k17h17 17 17 49780 44363 4 618925283104 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_94 : entry false policyP597k17h17 17 17 44363 34204 4 574132 67197 89597 = true := by
  decide +kernel

private theorem partP597k17h17_95 : entry false policyP597k17h17 17 17 34204 11094 4 686846991334 67197 89597 = true := by
  decide +kernel

private theorem chainP597k17h17_96 : ChainAt false policyP597k17h17 17 17 11094 67197 89597 :=
  ChainAt.close (by decide +kernel : min 89597 (Maple.exteriorCost 11094) < 67197)

private theorem chainP597k17h17_89 : ChainAt false policyP597k17h17 17 17 57655 67197 89597 :=
  ChainAt.cons partP597k17h17_89 (ChainAt.cons partP597k17h17_90 (ChainAt.cons partP597k17h17_91 (ChainAt.cons partP597k17h17_92 (ChainAt.cons partP597k17h17_93 (ChainAt.cons partP597k17h17_94 (ChainAt.cons partP597k17h17_95 (chainP597k17h17_96)))))))

private theorem chainP597k17h17_75 : ChainAt false policyP597k17h17 17 17 65955 67197 89597 :=
  ChainAt.cons partP597k17h17_75 (ChainAt.cons partP597k17h17_76 (ChainAt.cons partP597k17h17_77 (ChainAt.cons partP597k17h17_78 (ChainAt.cons partP597k17h17_79 (ChainAt.cons partP597k17h17_80 (ChainAt.cons partP597k17h17_81 (ChainAt.cons partP597k17h17_82 (ChainAt.cons partP597k17h17_83 (ChainAt.cons partP597k17h17_84 (ChainAt.cons partP597k17h17_85 (ChainAt.cons partP597k17h17_86 (ChainAt.cons partP597k17h17_87 (ChainAt.cons partP597k17h17_88 (chainP597k17h17_89))))))))))))))

private theorem chainP597k17h17_53 : ChainAt false policyP597k17h17 17 17 67684 44798 89597 :=
  ChainAt.split (mid:=67197) (ChainAt.cons partP597k17h17_54 (chainP597k17h17_55)) (ChainAt.cons partP597k17h17_74 (chainP597k17h17_75))

private theorem chainP597k17h17_20 : ChainAt false policyP597k17h17 17 17 71731 0 89597 :=
  ChainAt.split (mid:=44798) (ChainAt.cons partP597k17h17_21 (ChainAt.cons partP597k17h17_22 (ChainAt.cons partP597k17h17_23 (ChainAt.cons partP597k17h17_24 (chainP597k17h17_25))))) (ChainAt.cons partP597k17h17_49 (ChainAt.cons partP597k17h17_50 (ChainAt.cons partP597k17h17_51 (ChainAt.cons partP597k17h17_52 (chainP597k17h17_53)))))

private theorem partP597k17h17_97 : entry false policyP597k17h17 17 17 81569 77472 4 970385 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_98 : entry false policyP597k17h17 17 17 77472 74494 4 927613 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_99 : entry false policyP597k17h17 17 17 74494 72376 4 894913 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_100 : entry false policyP597k17h17 17 17 72376 70762 4 870711 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_101 : entry false policyP597k17h17 17 17 70762 69599 4 851681 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_102 : entry false policyP597k17h17 17 17 69599 68710 4 837625 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_103 : entry false policyP597k17h17 17 17 68710 67861 5 826673 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_104 : entry false policyP597k17h17 17 17 67861 67023 5 816039 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_105 : entry false policyP597k17h17 17 17 67023 66122 5 805363 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_106 : entry false policyP597k17h17 17 17 66122 65199 5 793677 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_107 : entry false policyP597k17h17 17 17 65199 64229 5 781471 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_108 : entry false policyP597k17h17 17 17 64229 63137 5 768367 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_109 : entry false policyP597k17h17 17 17 63137 62039 5 753255 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_110 : entry false policyP597k17h17 17 17 62039 60735 5 737647 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_111 : entry false policyP597k17h17 17 17 60735 59180 5 718517 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_112 : entry false policyP597k17h17 17 17 59180 57402 5 694775 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_113 : entry false policyP597k17h17 17 17 57402 55340 5 666201 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_114 : entry false policyP597k17h17 17 17 55340 52757 5 630785 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_115 : entry false policyP597k17h17 17 17 52757 48349 4 582012 89597 1000000 = true := by
  decide +kernel

private theorem partP597k17h17_116 : entry false policyP597k17h17 17 17 48349 38621 4 540857021754 89597 1000000 = true := by
  decide +kernel

private theorem chainP597k17h17_117 : ChainAt false policyP597k17h17 17 17 38621 89597 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 38621) < 89597)

private theorem chainP597k17h17_109 : ChainAt false policyP597k17h17 17 17 63137 89597 1000000 :=
  ChainAt.cons partP597k17h17_109 (ChainAt.cons partP597k17h17_110 (ChainAt.cons partP597k17h17_111 (ChainAt.cons partP597k17h17_112 (ChainAt.cons partP597k17h17_113 (ChainAt.cons partP597k17h17_114 (ChainAt.cons partP597k17h17_115 (ChainAt.cons partP597k17h17_116 (chainP597k17h17_117))))))))

private theorem chainP597k17h17_14 : ChainAt false policyP597k17h17 17 17 81569 0 1000000 :=
  ChainAt.split (mid:=89597) (ChainAt.cons partP597k17h17_15 (ChainAt.cons partP597k17h17_16 (ChainAt.cons partP597k17h17_17 (ChainAt.cons partP597k17h17_18 (ChainAt.cons partP597k17h17_19 (chainP597k17h17_20)))))) (ChainAt.cons partP597k17h17_97 (ChainAt.cons partP597k17h17_98 (ChainAt.cons partP597k17h17_99 (ChainAt.cons partP597k17h17_100 (ChainAt.cons partP597k17h17_101 (ChainAt.cons partP597k17h17_102 (ChainAt.cons partP597k17h17_103 (ChainAt.cons partP597k17h17_104 (ChainAt.cons partP597k17h17_105 (ChainAt.cons partP597k17h17_106 (ChainAt.cons partP597k17h17_107 (ChainAt.cons partP597k17h17_108 (chainP597k17h17_109)))))))))))))

private theorem chainP597k17h17_13 : ChainAt false policyP597k17h17 17 17 81821 0 1000000 :=
  ChainAt.cons partP597k17h17_13 (chainP597k17h17_14)

private theorem coverP597k17h17 : Covers false policyP597k17h17 17 17 :=
  ChainAt.cons partP597k17h17_0 (ChainAt.cons partP597k17h17_1 (ChainAt.cons partP597k17h17_2 (ChainAt.cons partP597k17h17_3 (ChainAt.cons partP597k17h17_4 (ChainAt.cons partP597k17h17_5 (ChainAt.cons partP597k17h17_6 (ChainAt.cons partP597k17h17_7 (ChainAt.cons partP597k17h17_8 (ChainAt.cons partP597k17h17_9 (ChainAt.cons partP597k17h17_10 (ChainAt.cons partP597k17h17_11 (ChainAt.cons partP597k17h17_12 (chainP597k17h17_13)))))))))))))

theorem rangeP597k17h17 : Section false 597 603 17 17 :=
  section_of (p:=9822) (u:=98332) (P:=34946) coverP597k17h17 tollP597k17h17 gainP597k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
