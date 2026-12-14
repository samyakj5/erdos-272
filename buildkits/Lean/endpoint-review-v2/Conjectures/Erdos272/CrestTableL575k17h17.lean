module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 575 to 576, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL575k17h17 : Mid.Policy := ⟨575, 576, 8, 5, 10055, 103050, false⟩

private theorem gainL575k17h17 : WorstPoint.Gram.checkGain true 16 40735 575 2 = true := by
  decide +kernel

private theorem tollL575k17h17 : WorstPoint.crestToll policyL575k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL575k17h17_0 : entry false policyL575k17h17 17 17 254000 160988 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_1 : entry false policyL575k17h17 17 17 160988 142915 4 1608445 0 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_2 : entry false policyL575k17h17 17 17 142915 133403 4 1515677 0 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_3 : entry false policyL575k17h17 17 17 133403 128367 4 1464487 0 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_4 : entry false policyL575k17h17 17 17 128367 125576 4 1436645 0 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_5 : entry false policyL575k17h17 17 17 125576 124042 4 1420981 0 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_6 : entry false policyL575k17h17 17 17 124042 118143 4 1412295 0 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_7 : entry false policyL575k17h17 17 17 118143 113118 4 1378389 0 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_8 : entry false policyL575k17h17 17 17 113118 109144 4 1348833 0 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_9 : entry false policyL575k17h17 17 17 109144 106544 4 1324989 0 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_10 : entry false policyL575k17h17 17 17 106544 104757 4 1309155 0 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_11 : entry false policyL575k17h17 17 17 104757 103640 4 1298159 0 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_12 : entry false policyL575k17h17 17 17 103640 102872 4 1291239 0 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_13 : entry false policyL575k17h17 17 17 102872 102398 4 1286459 0 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_14 : entry false policyL575k17h17 17 17 102398 102111 4 1283499 0 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_15 : entry false policyL575k17h17 17 17 102111 101835 4 1281705 0 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_17 : entry false policyL575k17h17 17 17 101835 95515 4 1279975 0 115078 = true := by
  decide +kernel

private theorem partL575k17h17_18 : entry false policyL575k17h17 17 17 95515 92273 4 1239733 0 115078 = true := by
  decide +kernel

private theorem partL575k17h17_19 : entry false policyL575k17h17 17 17 92273 90584 4 1218571 0 115078 = true := by
  decide +kernel

private theorem partL575k17h17_20 : entry false policyL575k17h17 17 17 90584 89756 4 1207399 0 115078 = true := by
  decide +kernel

private theorem partL575k17h17_21 : entry false policyL575k17h17 17 17 89756 89395 4 1201885 0 115078 = true := by
  decide +kernel

private theorem partL575k17h17_23 : entry false policyL575k17h17 17 17 89395 85905 4 1199471 0 57539 = true := by
  decide +kernel

private theorem partL575k17h17_24 : entry false policyL575k17h17 17 17 85905 84010 4 1175895 0 57539 = true := by
  decide +kernel

private theorem partL575k17h17_25 : entry false policyL575k17h17 17 17 84010 83078 4 1162891 0 57539 = true := by
  decide +kernel

private theorem partL575k17h17_26 : entry false policyL575k17h17 17 17 83078 82620 4 1156443 0 57539 = true := by
  decide +kernel

private theorem partL575k17h17_27 : entry false policyL575k17h17 17 17 82620 82383 4 1153259 0 57539 = true := by
  decide +kernel

private theorem partL575k17h17_29 : entry false policyL575k17h17 17 17 82383 80410 4 1151609 0 28769 = true := by
  decide +kernel

private theorem partL575k17h17_30 : entry false policyL575k17h17 17 17 80410 79503 4 1137779 0 28769 = true := by
  decide +kernel

private theorem partL575k17h17_31 : entry false policyL575k17h17 17 17 79503 78981 4 1131363 0 28769 = true := by
  decide +kernel

private theorem partL575k17h17_32 : entry false policyL575k17h17 17 17 78981 78657 4 747035874688 0 28769 = true := by
  decide +kernel

private theorem partL575k17h17_33 : entry false policyL575k17h17 17 17 78657 78174 4 748385873730 0 28769 = true := by
  decide +kernel

private theorem partL575k17h17_34 : entry false policyL575k17h17 17 17 78174 77476 4 750401872296 0 28769 = true := by
  decide +kernel

private theorem partL575k17h17_35 : entry false policyL575k17h17 17 17 77476 76430 4 753317870208 0 28769 = true := by
  decide +kernel

private theorem partL575k17h17_36 : entry false policyL575k17h17 17 17 76430 74922 4 757695867044 0 28769 = true := by
  decide +kernel

private theorem partL575k17h17_37 : entry false policyL575k17h17 17 17 74922 72643 4 764025862410 0 28769 = true := by
  decide +kernel

private theorem partL575k17h17_38 : entry false policyL575k17h17 17 17 72643 69297 4 773633855238 0 28769 = true := by
  decide +kernel

private theorem partL575k17h17_39 : entry false policyL575k17h17 17 17 69297 64357 4 787825844308 0 28769 = true := by
  decide +kernel

private theorem partL575k17h17_40 : entry false policyL575k17h17 17 17 64357 57099 4 808979827236 0 28769 = true := by
  decide +kernel

private theorem partL575k17h17_41 : entry false policyL575k17h17 17 17 57099 46374 4 840503799828 0 28769 = true := by
  decide +kernel

private theorem partL575k17h17_42 : entry false policyL575k17h17 17 17 46374 30280 4 888107753002 0 28769 = true := by
  decide +kernel

private theorem partL575k17h17_43 : entry false policyL575k17h17 17 17 30280 4047 4 699556 0 28769 = true := by
  decide +kernel

private theorem partL575k17h17_44 : entry false policyL575k17h17 17 17 4047 0 2 257976 0 28769 = true := by
  decide +kernel

private theorem chainL575k17h17_41 : ChainAt false policyL575k17h17 17 17 57099 0 28769 :=
  ChainAt.cons partL575k17h17_41 (ChainAt.cons partL575k17h17_42 (ChainAt.cons partL575k17h17_43 (ChainAt.endAt partL575k17h17_44)))

private theorem partL575k17h17_45 : entry false policyL575k17h17 17 17 82383 81124 4 1105697 28769 57539 = true := by
  decide +kernel

private theorem partL575k17h17_46 : entry false policyL575k17h17 17 17 81124 80507 4 1096011 28769 57539 = true := by
  decide +kernel

private theorem partL575k17h17_47 : entry false policyL575k17h17 17 17 80507 80212 4 1091229 28769 57539 = true := by
  decide +kernel

private theorem partL575k17h17_49 : entry false policyL575k17h17 17 17 80212 79047 4 1088937 28769 43154 = true := by
  decide +kernel

private theorem partL575k17h17_50 : entry false policyL575k17h17 17 17 79047 77646 4 637499717326 28769 43154 = true := by
  decide +kernel

private theorem partL575k17h17_51 : entry false policyL575k17h17 17 17 77646 75569 4 643247712012 28769 43154 = true := by
  decide +kernel

private theorem partL575k17h17_52 : entry false policyL575k17h17 17 17 75569 72520 4 651801703940 28769 43154 = true := by
  decide +kernel

private theorem partL575k17h17_53 : entry false policyL575k17h17 17 17 72520 67996 4 664429691644 28769 43154 = true := by
  decide +kernel

private theorem partL575k17h17_54 : entry false policyL575k17h17 17 17 67996 61300 4 683317672316 28769 43154 = true := by
  decide +kernel

private theorem partL575k17h17_55 : entry false policyL575k17h17 17 17 61300 51307 4 711623640978 28769 43154 = true := by
  decide +kernel

private theorem partL575k17h17_56 : entry false policyL575k17h17 17 17 51307 36186 4 754677586484 28769 43154 = true := by
  decide +kernel

private theorem partL575k17h17_57 : entry false policyL575k17h17 17 17 36186 12557 4 821819476276 28769 43154 = true := by
  decide +kernel

private theorem chainL575k17h17_58 : ChainAt false policyL575k17h17 17 17 12557 28769 43154 :=
  ChainAt.close (by decide +kernel : min 43154 (Maple.exteriorCost 12557) < 28769)

private theorem chainL575k17h17_57 : ChainAt false policyL575k17h17 17 17 36186 28769 43154 :=
  ChainAt.cons partL575k17h17_57 (chainL575k17h17_58)

private theorem partL575k17h17_59 : entry false policyL575k17h17 17 17 80212 79246 4 1062245 43154 57539 = true := by
  decide +kernel

private theorem partL575k17h17_60 : entry false policyL575k17h17 17 17 79246 78731 4 1054265 43154 57539 = true := by
  decide +kernel

private theorem partL575k17h17_61 : entry false policyL575k17h17 17 17 78731 78335 4 584705634686 43154 57539 = true := by
  decide +kernel

private theorem partL575k17h17_62 : entry false policyL575k17h17 17 17 78335 77769 4 586315632990 43154 57539 = true := by
  decide +kernel

private theorem partL575k17h17_63 : entry false policyL575k17h17 17 17 77769 76925 4 588621630554 43154 57539 = true := by
  decide +kernel

private theorem partL575k17h17_64 : entry false policyL575k17h17 17 17 76925 75710 4 592063626876 43154 57539 = true := by
  decide +kernel

private theorem partL575k17h17_65 : entry false policyL575k17h17 17 17 75710 73908 4 597031621502 43154 57539 = true := by
  decide +kernel

private theorem partL575k17h17_66 : entry false policyL575k17h17 17 17 73908 71218 4 604421613340 43154 57539 = true := by
  decide +kernel

private theorem partL575k17h17_67 : entry false policyL575k17h17 17 17 71218 67262 4 615503600700 43154 57539 = true := by
  decide +kernel

private theorem partL575k17h17_68 : entry false policyL575k17h17 17 17 67262 61377 4 631919581044 43154 57539 = true := by
  decide +kernel

private theorem partL575k17h17_69 : entry false policyL575k17h17 17 17 61377 52627 4 656603549072 43154 57539 = true := by
  decide +kernel

private theorem partL575k17h17_70 : entry false policyL575k17h17 17 17 52627 39426 4 693909493832 43154 57539 = true := by
  decide +kernel

private theorem partL575k17h17_71 : entry false policyL575k17h17 17 17 39426 18808 4 751657382800 43154 57539 = true := by
  decide +kernel

private theorem chainL575k17h17_72 : ChainAt false policyL575k17h17 17 17 18808 43154 57539 :=
  ChainAt.close (by decide +kernel : min 57539 (Maple.exteriorCost 18808) < 43154)

private theorem chainL575k17h17_67 : ChainAt false policyL575k17h17 17 17 71218 43154 57539 :=
  ChainAt.cons partL575k17h17_67 (ChainAt.cons partL575k17h17_68 (ChainAt.cons partL575k17h17_69 (ChainAt.cons partL575k17h17_70 (ChainAt.cons partL575k17h17_71 (chainL575k17h17_72)))))

private theorem chainL575k17h17_48 : ChainAt false policyL575k17h17 17 17 80212 28769 57539 :=
  ChainAt.split (mid:=43154) (ChainAt.cons partL575k17h17_49 (ChainAt.cons partL575k17h17_50 (ChainAt.cons partL575k17h17_51 (ChainAt.cons partL575k17h17_52 (ChainAt.cons partL575k17h17_53 (ChainAt.cons partL575k17h17_54 (ChainAt.cons partL575k17h17_55 (ChainAt.cons partL575k17h17_56 (chainL575k17h17_57))))))))) (ChainAt.cons partL575k17h17_59 (ChainAt.cons partL575k17h17_60 (ChainAt.cons partL575k17h17_61 (ChainAt.cons partL575k17h17_62 (ChainAt.cons partL575k17h17_63 (ChainAt.cons partL575k17h17_64 (ChainAt.cons partL575k17h17_65 (ChainAt.cons partL575k17h17_66 (chainL575k17h17_67)))))))))

private theorem chainL575k17h17_28 : ChainAt false policyL575k17h17 17 17 82383 0 57539 :=
  ChainAt.split (mid:=28769) (ChainAt.cons partL575k17h17_29 (ChainAt.cons partL575k17h17_30 (ChainAt.cons partL575k17h17_31 (ChainAt.cons partL575k17h17_32 (ChainAt.cons partL575k17h17_33 (ChainAt.cons partL575k17h17_34 (ChainAt.cons partL575k17h17_35 (ChainAt.cons partL575k17h17_36 (ChainAt.cons partL575k17h17_37 (ChainAt.cons partL575k17h17_38 (ChainAt.cons partL575k17h17_39 (ChainAt.cons partL575k17h17_40 (chainL575k17h17_41))))))))))))) (ChainAt.cons partL575k17h17_45 (ChainAt.cons partL575k17h17_46 (ChainAt.cons partL575k17h17_47 (chainL575k17h17_48))))

private theorem chainL575k17h17_27 : ChainAt false policyL575k17h17 17 17 82620 0 57539 :=
  ChainAt.cons partL575k17h17_27 (chainL575k17h17_28)

private theorem partL575k17h17_73 : entry false policyL575k17h17 17 17 89395 87208 4 1110181 57539 115078 = true := by
  decide +kernel

private theorem partL575k17h17_74 : entry false policyL575k17h17 17 17 87208 85769 4 1092375 57539 115078 = true := by
  decide +kernel

private theorem partL575k17h17_75 : entry false policyL575k17h17 17 17 85769 84982 4 1080481 57539 115078 = true := by
  decide +kernel

private theorem partL575k17h17_76 : entry false policyL575k17h17 17 17 84982 84572 4 1073913 57539 115078 = true := by
  decide +kernel

private theorem partL575k17h17_78 : entry false policyL575k17h17 17 17 84572 82713 4 1070473 57539 86308 = true := by
  decide +kernel

private theorem partL575k17h17_79 : entry false policyL575k17h17 17 17 82713 81716 4 1054719 57539 86308 = true := by
  decide +kernel

private theorem partL575k17h17_80 : entry false policyL575k17h17 17 17 81716 81210 4 1046161 57539 86308 = true := by
  decide +kernel

private theorem partL575k17h17_81 : entry false policyL575k17h17 17 17 81210 80951 4 1041787 57539 86308 = true := by
  decide +kernel

private theorem partL575k17h17_83 : entry false policyL575k17h17 17 17 80951 79823 4 1039539 57539 71923 = true := by
  decide +kernel

private theorem partL575k17h17_84 : entry false policyL575k17h17 17 17 79823 79149 4 1029687 57539 71923 = true := by
  decide +kernel

private theorem partL575k17h17_85 : entry false policyL575k17h17 17 17 79149 78812 4 1023751 57539 71923 = true := by
  decide +kernel

private theorem partL575k17h17_87 : entry false policyL575k17h17 17 17 78812 77860 4 530643551408 57539 64731 = true := by
  decide +kernel

private theorem partL575k17h17_88 : entry false policyL575k17h17 17 17 77860 76447 4 534489546772 57539 64731 = true := by
  decide +kernel

private theorem partL575k17h17_89 : entry false policyL575k17h17 17 17 76447 74381 4 540209539752 57539 64731 = true := by
  decide +kernel

private theorem partL575k17h17_90 : entry false policyL575k17h17 17 17 74381 71286 4 548605529184 57539 64731 = true := by
  decide +kernel

private theorem partL575k17h17_91 : entry false policyL575k17h17 17 17 71286 66637 4 561247512606 57539 64731 = true := by
  decide +kernel

private theorem partL575k17h17_92 : entry false policyL575k17h17 17 17 66637 59652 4 580395485826 57539 64731 = true := by
  decide +kernel

private theorem partL575k17h17_93 : entry false policyL575k17h17 17 17 59652 49048 4 609525440408 57539 64731 = true := by
  decide +kernel

private theorem partL575k17h17_94 : entry false policyL575k17h17 17 17 49048 32634 4 654621354328 57539 64731 = true := by
  decide +kernel

private theorem partL575k17h17_95 : entry false policyL575k17h17 17 17 32634 5175 4 726669119256 57539 64731 = true := by
  decide +kernel

private theorem chainL575k17h17_96 : ChainAt false policyL575k17h17 17 17 5175 57539 64731 :=
  ChainAt.close (by decide +kernel : min 64731 (Maple.exteriorCost 5175) < 57539)

private theorem chainL575k17h17_91 : ChainAt false policyL575k17h17 17 17 71286 57539 64731 :=
  ChainAt.cons partL575k17h17_91 (ChainAt.cons partL575k17h17_92 (ChainAt.cons partL575k17h17_93 (ChainAt.cons partL575k17h17_94 (ChainAt.cons partL575k17h17_95 (chainL575k17h17_96)))))

private theorem partL575k17h17_97 : entry false policyL575k17h17 17 17 78812 78039 4 1004699 64731 71923 = true := by
  decide +kernel

private theorem partL575k17h17_98 : entry false policyL575k17h17 17 17 78039 77232 4 507021504594 64731 71923 = true := by
  decide +kernel

private theorem partL575k17h17_99 : entry false policyL575k17h17 17 17 77232 76052 4 510273500348 64731 71923 = true := by
  decide +kernel

private theorem partL575k17h17_100 : entry false policyL575k17h17 17 17 76052 74283 4 515037494026 64731 71923 = true := by
  decide +kernel

private theorem partL575k17h17_101 : entry false policyL575k17h17 17 17 74283 71612 4 522201484294 64731 71923 = true := by
  decide +kernel

private theorem partL575k17h17_102 : entry false policyL575k17h17 17 17 71612 67623 4 533067468974 64731 71923 = true := by
  decide +kernel

private theorem partL575k17h17_103 : entry false policyL575k17h17 17 17 67623 61609 4 549409444536 64731 71923 = true := by
  decide +kernel

private theorem partL575k17h17_104 : entry false policyL575k17h17 17 17 61609 52534 4 574309403454 64731 71923 = true := by
  decide +kernel

private theorem partL575k17h17_105 : entry false policyL575k17h17 17 17 52534 38508 4 612507328108 64731 71923 = true := by
  decide +kernel

private theorem partL575k17h17_106 : entry false policyL575k17h17 17 17 38508 15393 4 673119145268 64731 71923 = true := by
  decide +kernel

private theorem chainL575k17h17_107 : ChainAt false policyL575k17h17 17 17 15393 64731 71923 :=
  ChainAt.close (by decide +kernel : min 71923 (Maple.exteriorCost 15393) < 64731)

private theorem chainL575k17h17_101 : ChainAt false policyL575k17h17 17 17 74283 64731 71923 :=
  ChainAt.cons partL575k17h17_101 (ChainAt.cons partL575k17h17_102 (ChainAt.cons partL575k17h17_103 (ChainAt.cons partL575k17h17_104 (ChainAt.cons partL575k17h17_105 (ChainAt.cons partL575k17h17_106 (chainL575k17h17_107))))))

private theorem chainL575k17h17_86 : ChainAt false policyL575k17h17 17 17 78812 57539 71923 :=
  ChainAt.split (mid:=64731) (ChainAt.cons partL575k17h17_87 (ChainAt.cons partL575k17h17_88 (ChainAt.cons partL575k17h17_89 (ChainAt.cons partL575k17h17_90 (chainL575k17h17_91))))) (ChainAt.cons partL575k17h17_97 (ChainAt.cons partL575k17h17_98 (ChainAt.cons partL575k17h17_99 (ChainAt.cons partL575k17h17_100 (chainL575k17h17_101)))))

private theorem partL575k17h17_108 : entry false policyL575k17h17 17 17 80951 79887 4 1007895 71923 86308 = true := by
  decide +kernel

private theorem partL575k17h17_109 : entry false policyL575k17h17 17 17 79887 79246 4 997945 71923 86308 = true := by
  decide +kernel

private theorem partL575k17h17_110 : entry false policyL575k17h17 17 17 79246 78879 4 991895 71923 86308 = true := by
  decide +kernel

private theorem partL575k17h17_111 : entry false policyL575k17h17 17 17 78879 78659 4 988411 71923 86308 = true := by
  decide +kernel

private theorem partL575k17h17_113 : entry false policyL575k17h17 17 17 78659 77962 4 986317 71923 79115 = true := by
  decide +kernel

private theorem partL575k17h17_114 : entry false policyL575k17h17 17 17 77962 77586 4 979643 71923 79115 = true := by
  decide +kernel

private theorem partL575k17h17_115 : entry false policyL575k17h17 17 17 77586 77064 4 482179458198 71923 79115 = true := by
  decide +kernel

private theorem partL575k17h17_116 : entry false policyL575k17h17 17 17 77064 76264 4 484277455242 71923 79115 = true := by
  decide +kernel

private theorem partL575k17h17_117 : entry false policyL575k17h17 17 17 76264 75065 4 487493450650 71923 79115 = true := by
  decide +kernel

private theorem partL575k17h17_118 : entry false policyL575k17h17 17 17 75065 73295 4 492327443640 71923 79115 = true := by
  decide +kernel

private theorem partL575k17h17_119 : entry false policyL575k17h17 17 17 73295 70648 4 499481432984 71923 79115 = true := by
  decide +kernel

private theorem partL575k17h17_120 : entry false policyL575k17h17 17 17 70648 66656 4 510231416320 71923 79115 = true := by
  decide +kernel

private theorem partL575k17h17_121 : entry false policyL575k17h17 17 17 66656 60634 4 526553389314 71923 79115 = true := by
  decide +kernel

private theorem partL575k17h17_122 : entry false policyL575k17h17 17 17 60634 51449 4 551439343350 71923 79115 = true := by
  decide +kernel

private theorem partL575k17h17_123 : entry false policyL575k17h17 17 17 51449 37111 4 590029255546 71923 79115 = true := by
  decide +kernel

private theorem partL575k17h17_124 : entry false policyL575k17h17 17 17 37111 11743 4 651900996952 71923 79115 = true := by
  decide +kernel

private theorem chainL575k17h17_125 : ChainAt false policyL575k17h17 17 17 11743 71923 79115 :=
  ChainAt.close (by decide +kernel : min 79115 (Maple.exteriorCost 11743) < 71923)

private theorem chainL575k17h17_116 : ChainAt false policyL575k17h17 17 17 77064 71923 79115 :=
  ChainAt.cons partL575k17h17_116 (ChainAt.cons partL575k17h17_117 (ChainAt.cons partL575k17h17_118 (ChainAt.cons partL575k17h17_119 (ChainAt.cons partL575k17h17_120 (ChainAt.cons partL575k17h17_121 (ChainAt.cons partL575k17h17_122 (ChainAt.cons partL575k17h17_123 (ChainAt.cons partL575k17h17_124 (chainL575k17h17_125)))))))))

private theorem partL575k17h17_126 : entry false policyL575k17h17 17 17 78659 77940 4 968377 79115 86308 = true := by
  decide +kernel

private theorem partL575k17h17_127 : entry false policyL575k17h17 17 17 77940 77510 4 961215 79115 86308 = true := by
  decide +kernel

private theorem partL575k17h17_128 : entry false policyL575k17h17 17 17 77510 77283 4 956901 79115 86308 = true := by
  decide +kernel

private theorem partL575k17h17_129 : entry false policyL575k17h17 17 17 77283 77047 4 456811411422 79115 86308 = true := by
  decide +kernel

private theorem partL575k17h17_130 : entry false policyL575k17h17 17 17 77047 76687 4 457757409984 79115 86308 = true := by
  decide +kernel

private theorem partL575k17h17_131 : entry false policyL575k17h17 17 17 76687 76173 4 459199407774 79115 86308 = true := by
  decide +kernel

private theorem partL575k17h17_132 : entry false policyL575k17h17 17 17 76173 75395 4 461259404590 79115 86308 = true := by
  decide +kernel

private theorem partL575k17h17_133 : entry false policyL575k17h17 17 17 75395 74240 4 464383399710 79115 86308 = true := by
  decide +kernel

private theorem partL575k17h17_134 : entry false policyL575k17h17 17 17 74240 72486 4 469027392316 79115 86308 = true := by
  decide +kernel

private theorem partL575k17h17_135 : entry false policyL575k17h17 17 17 72486 69873 4 476103380738 79115 86308 = true := by
  decide +kernel

private theorem partL575k17h17_136 : entry false policyL575k17h17 17 17 69873 65943 4 486691362634 79115 86308 = true := by
  decide +kernel

private theorem partL575k17h17_137 : entry false policyL575k17h17 17 17 65943 59968 4 502725333198 79115 86308 = true := by
  decide +kernel

private theorem partL575k17h17_138 : entry false policyL575k17h17 17 17 59968 50773 4 527355282058 79115 86308 = true := by
  decide +kernel

private theorem partL575k17h17_139 : entry false policyL575k17h17 17 17 50773 36196 4 565887179826 79115 86308 = true := by
  decide +kernel

private theorem chainL575k17h17_140 : ChainAt false policyL575k17h17 17 17 36196 79115 86308 :=
  ChainAt.close (by decide +kernel : min 86308 (Maple.exteriorCost 36196) < 79115)

private theorem chainL575k17h17_129 : ChainAt false policyL575k17h17 17 17 77283 79115 86308 :=
  ChainAt.cons partL575k17h17_129 (ChainAt.cons partL575k17h17_130 (ChainAt.cons partL575k17h17_131 (ChainAt.cons partL575k17h17_132 (ChainAt.cons partL575k17h17_133 (ChainAt.cons partL575k17h17_134 (ChainAt.cons partL575k17h17_135 (ChainAt.cons partL575k17h17_136 (ChainAt.cons partL575k17h17_137 (ChainAt.cons partL575k17h17_138 (ChainAt.cons partL575k17h17_139 (chainL575k17h17_140)))))))))))

private theorem chainL575k17h17_112 : ChainAt false policyL575k17h17 17 17 78659 71923 86308 :=
  ChainAt.split (mid:=79115) (ChainAt.cons partL575k17h17_113 (ChainAt.cons partL575k17h17_114 (ChainAt.cons partL575k17h17_115 (chainL575k17h17_116)))) (ChainAt.cons partL575k17h17_126 (ChainAt.cons partL575k17h17_127 (ChainAt.cons partL575k17h17_128 (chainL575k17h17_129))))

private theorem chainL575k17h17_82 : ChainAt false policyL575k17h17 17 17 80951 57539 86308 :=
  ChainAt.split (mid:=71923) (ChainAt.cons partL575k17h17_83 (ChainAt.cons partL575k17h17_84 (ChainAt.cons partL575k17h17_85 (chainL575k17h17_86)))) (ChainAt.cons partL575k17h17_108 (ChainAt.cons partL575k17h17_109 (ChainAt.cons partL575k17h17_110 (ChainAt.cons partL575k17h17_111 (chainL575k17h17_112)))))

private theorem partL575k17h17_141 : entry false policyL575k17h17 17 17 84572 82804 4 1008285 86308 115078 = true := by
  decide +kernel

private theorem partL575k17h17_142 : entry false policyL575k17h17 17 17 82804 81814 4 991111 86308 115078 = true := by
  decide +kernel

private theorem partL575k17h17_143 : entry false policyL575k17h17 17 17 81814 81248 4 981333 86308 115078 = true := by
  decide +kernel

private theorem partL575k17h17_144 : entry false policyL575k17h17 17 17 81248 80956 4 975691 86308 115078 = true := by
  decide +kernel

private theorem partL575k17h17_146 : entry false policyL575k17h17 17 17 80956 79783 4 972763 86308 100693 = true := by
  decide +kernel

private theorem partL575k17h17_147 : entry false policyL575k17h17 17 17 79783 79076 4 960895 86308 100693 = true := by
  decide +kernel

private theorem partL575k17h17_148 : entry false policyL575k17h17 17 17 79076 78668 4 953655 86308 100693 = true := by
  decide +kernel

private theorem partL575k17h17_149 : entry false policyL575k17h17 17 17 78668 78424 4 949445 86308 100693 = true := by
  decide +kernel

private theorem partL575k17h17_151 : entry false policyL575k17h17 17 17 78424 77737 4 946917 86308 93500 = true := by
  decide +kernel

private theorem partL575k17h17_152 : entry false policyL575k17h17 17 17 77737 77254 5 939753 86308 93500 = true := by
  decide +kernel

private theorem partL575k17h17_153 : entry false policyL575k17h17 17 17 77254 76864 5 934677 86308 93500 = true := by
  decide +kernel

private theorem partL575k17h17_154 : entry false policyL575k17h17 17 17 76864 76525 5 930553 86308 93500 = true := by
  decide +kernel

private theorem partL575k17h17_155 : entry false policyL575k17h17 17 17 76525 76266 5 926949 86308 93500 = true := by
  decide +kernel

private theorem partL575k17h17_156 : entry false policyL575k17h17 17 17 76266 75919 4 434369358552 86308 93500 = true := by
  decide +kernel

private theorem partL575k17h17_157 : entry false policyL575k17h17 17 17 75919 75415 4 435755356218 86308 93500 = true := by
  decide +kernel

private theorem partL575k17h17_158 : entry false policyL575k17h17 17 17 75415 74679 4 437771352796 86308 93500 = true := by
  decide +kernel

private theorem partL575k17h17_159 : entry false policyL575k17h17 17 17 74679 73558 4 440719347732 86308 93500 = true := by
  decide +kernel

private theorem partL575k17h17_160 : entry false policyL575k17h17 17 17 73558 71873 4 445219339858 86308 93500 = true := by
  decide +kernel

private theorem partL575k17h17_161 : entry false policyL575k17h17 17 17 71873 69325 4 451999327626 86308 93500 = true := by
  decide +kernel

private theorem partL575k17h17_162 : entry false policyL575k17h17 17 17 69325 65473 4 462297308148 86308 93500 = true := by
  decide +kernel

private theorem partL575k17h17_163 : entry false policyL575k17h17 17 17 65473 59620 4 477969276108 86308 93500 = true := by
  decide +kernel

private theorem partL575k17h17_164 : entry false policyL575k17h17 17 17 59620 50504 4 502023219676 86308 93500 = true := by
  decide +kernel

private theorem partL575k17h17_165 : entry false policyL575k17h17 17 17 50504 35734 4 540097100146 86308 93500 = true := by
  decide +kernel

private theorem chainL575k17h17_166 : ChainAt false policyL575k17h17 17 17 35734 86308 93500 :=
  ChainAt.close (by decide +kernel : min 93500 (Maple.exteriorCost 35734) < 86308)

private theorem chainL575k17h17_154 : ChainAt false policyL575k17h17 17 17 76864 86308 93500 :=
  ChainAt.cons partL575k17h17_154 (ChainAt.cons partL575k17h17_155 (ChainAt.cons partL575k17h17_156 (ChainAt.cons partL575k17h17_157 (ChainAt.cons partL575k17h17_158 (ChainAt.cons partL575k17h17_159 (ChainAt.cons partL575k17h17_160 (ChainAt.cons partL575k17h17_161 (ChainAt.cons partL575k17h17_162 (ChainAt.cons partL575k17h17_163 (ChainAt.cons partL575k17h17_164 (ChainAt.cons partL575k17h17_165 (chainL575k17h17_166))))))))))))

private theorem partL575k17h17_167 : entry false policyL575k17h17 17 17 78424 77497 5 926551 93500 100693 = true := by
  decide +kernel

private theorem partL575k17h17_168 : entry false policyL575k17h17 17 17 77497 76740 5 916405 93500 100693 = true := by
  decide +kernel

private theorem partL575k17h17_169 : entry false policyL575k17h17 17 17 76740 76106 5 908013 93500 100693 = true := by
  decide +kernel

private theorem partL575k17h17_170 : entry false policyL575k17h17 17 17 76106 75542 5 900909 93500 100693 = true := by
  decide +kernel

private theorem partL575k17h17_171 : entry false policyL575k17h17 17 17 75542 75084 5 894529 93500 100693 = true := by
  decide +kernel

private theorem partL575k17h17_172 : entry false policyL575k17h17 17 17 75084 74527 4 412651301954 93500 100693 = true := by
  decide +kernel

private theorem partL575k17h17_173 : entry false policyL575k17h17 17 17 74527 73693 4 414875297772 93500 100693 = true := by
  decide +kernel

private theorem partL575k17h17_174 : entry false policyL575k17h17 17 17 73693 72413 4 418209291402 93500 100693 = true := by
  decide +kernel

private theorem partL575k17h17_175 : entry false policyL575k17h17 17 17 72413 70511 4 423337281362 93500 100693 = true := by
  decide +kernel

private theorem partL575k17h17_176 : entry false policyL575k17h17 17 17 70511 67600 4 430983265810 93500 100693 = true := by
  decide +kernel

private theorem partL575k17h17_177 : entry false policyL575k17h17 17 17 67600 63118 4 442741240350 93500 100693 = true := by
  decide +kernel

private theorem partL575k17h17_178 : entry false policyL575k17h17 17 17 63118 56161 4 460985196340 93500 100693 = true := by
  decide +kernel

private theorem partL575k17h17_179 : entry false policyL575k17h17 17 17 56161 45025 4 489643110902 93500 100693 = true := by
  decide +kernel

private theorem partL575k17h17_180 : entry false policyL575k17h17 17 17 45025 22313 4 536426812780 93500 100693 = true := by
  decide +kernel

private theorem chainL575k17h17_181 : ChainAt false policyL575k17h17 17 17 22313 93500 100693 :=
  ChainAt.close (by decide +kernel : min 100693 (Maple.exteriorCost 22313) < 93500)

private theorem chainL575k17h17_170 : ChainAt false policyL575k17h17 17 17 76106 93500 100693 :=
  ChainAt.cons partL575k17h17_170 (ChainAt.cons partL575k17h17_171 (ChainAt.cons partL575k17h17_172 (ChainAt.cons partL575k17h17_173 (ChainAt.cons partL575k17h17_174 (ChainAt.cons partL575k17h17_175 (ChainAt.cons partL575k17h17_176 (ChainAt.cons partL575k17h17_177 (ChainAt.cons partL575k17h17_178 (ChainAt.cons partL575k17h17_179 (ChainAt.cons partL575k17h17_180 (chainL575k17h17_181)))))))))))

private theorem chainL575k17h17_150 : ChainAt false policyL575k17h17 17 17 78424 86308 100693 :=
  ChainAt.split (mid:=93500) (ChainAt.cons partL575k17h17_151 (ChainAt.cons partL575k17h17_152 (ChainAt.cons partL575k17h17_153 (chainL575k17h17_154)))) (ChainAt.cons partL575k17h17_167 (ChainAt.cons partL575k17h17_168 (ChainAt.cons partL575k17h17_169 (chainL575k17h17_170))))

private theorem partL575k17h17_182 : entry false policyL575k17h17 17 17 80956 79579 4 933121 100693 115078 = true := by
  decide +kernel

private theorem partL575k17h17_183 : entry false policyL575k17h17 17 17 79579 78708 4 917833 100693 115078 = true := by
  decide +kernel

private theorem partL575k17h17_184 : entry false policyL575k17h17 17 17 78708 78142 5 907991 100693 115078 = true := by
  decide +kernel

private theorem partL575k17h17_185 : entry false policyL575k17h17 17 17 78142 77625 5 901521 100693 115078 = true := by
  decide +kernel

private theorem partL575k17h17_186 : entry false policyL575k17h17 17 17 77625 77164 5 895559 100693 115078 = true := by
  decide +kernel

private theorem partL575k17h17_187 : entry false policyL575k17h17 17 17 77164 76771 5 890199 100693 115078 = true := by
  decide +kernel

private theorem partL575k17h17_188 : entry false policyL575k17h17 17 17 76771 76427 5 885595 100693 115078 = true := by
  decide +kernel

private theorem partL575k17h17_189 : entry false policyL575k17h17 17 17 76427 76149 5 881539 100693 115078 = true := by
  decide +kernel

private theorem partL575k17h17_190 : entry false policyL575k17h17 17 17 76149 75864 5 878245 100693 115078 = true := by
  decide +kernel

private theorem partL575k17h17_191 : entry false policyL575k17h17 17 17 75864 75628 5 874851 100693 115078 = true := by
  decide +kernel

private theorem partL575k17h17_192 : entry false policyL575k17h17 17 17 75628 75396 5 872027 100693 115078 = true := by
  decide +kernel

private theorem partL575k17h17_194 : entry false policyL575k17h17 17 17 75396 74496 5 869239 100693 107885 = true := by
  decide +kernel

private theorem partL575k17h17_195 : entry false policyL575k17h17 17 17 74496 73726 5 858311 100693 107885 = true := by
  decide +kernel

private theorem partL575k17h17_196 : entry false policyL575k17h17 17 17 73726 72782 4 391689240502 100693 107885 = true := by
  decide +kernel

private theorem partL575k17h17_197 : entry false policyL575k17h17 17 17 72782 71351 4 395457232432 100693 107885 = true := by
  decide +kernel

private theorem partL575k17h17_198 : entry false policyL575k17h17 17 17 71351 69155 4 401181219778 100693 107885 = true := by
  decide +kernel

private theorem partL575k17h17_199 : entry false policyL575k17h17 17 17 69155 65756 4 409997199266 100693 107885 = true := by
  decide +kernel

private theorem partL575k17h17_200 : entry false policyL575k17h17 17 17 65756 60493 4 423721164442 100693 107885 = true := by
  decide +kernel

private theorem partL575k17h17_201 : entry false policyL575k17h17 17 17 60493 52096 4 445163100504 100693 107885 = true := by
  decide +kernel

private theorem partL575k17h17_202 : entry false policyL575k17h17 17 17 52096 37616 4 479866946580 100693 107885 = true := by
  decide +kernel

private theorem chainL575k17h17_203 : ChainAt false policyL575k17h17 17 17 37616 100693 107885 :=
  ChainAt.close (by decide +kernel : min 107885 (Maple.exteriorCost 37616) < 100693)

private theorem partL575k17h17_204 : entry false policyL575k17h17 17 17 75396 73908 5 843631 107885 115078 = true := by
  decide +kernel

private theorem partL575k17h17_205 : entry false policyL575k17h17 17 17 73908 72526 5 824265 107885 115078 = true := by
  decide +kernel

private theorem partL575k17h17_206 : entry false policyL575k17h17 17 17 72526 71176 4 370161175864 107885 115078 = true := by
  decide +kernel

private theorem partL575k17h17_207 : entry false policyL575k17h17 17 17 71176 69086 4 375545162534 107885 115078 = true := by
  decide +kernel

private theorem partL575k17h17_208 : entry false policyL575k17h17 17 17 69086 65819 4 383907140638 107885 115078 = true := by
  decide +kernel

private theorem partL575k17h17_209 : entry false policyL575k17h17 17 17 65819 60659 4 397051102726 107885 115078 = true := by
  decide +kernel

private theorem partL575k17h17_210 : entry false policyL575k17h17 17 17 60659 52246 4 417991029726 107885 115078 = true := by
  decide +kernel

private theorem partL575k17h17_211 : entry false policyL575k17h17 17 17 52246 35210 4 452616811226 107885 115078 = true := by
  decide +kernel

private theorem chainL575k17h17_212 : ChainAt false policyL575k17h17 17 17 35210 107885 115078 :=
  ChainAt.close (by decide +kernel : min 115078 (Maple.exteriorCost 35210) < 107885)

private theorem chainL575k17h17_193 : ChainAt false policyL575k17h17 17 17 75396 100693 115078 :=
  ChainAt.split (mid:=107885) (ChainAt.cons partL575k17h17_194 (ChainAt.cons partL575k17h17_195 (ChainAt.cons partL575k17h17_196 (ChainAt.cons partL575k17h17_197 (ChainAt.cons partL575k17h17_198 (ChainAt.cons partL575k17h17_199 (ChainAt.cons partL575k17h17_200 (ChainAt.cons partL575k17h17_201 (ChainAt.cons partL575k17h17_202 (chainL575k17h17_203)))))))))) (ChainAt.cons partL575k17h17_204 (ChainAt.cons partL575k17h17_205 (ChainAt.cons partL575k17h17_206 (ChainAt.cons partL575k17h17_207 (ChainAt.cons partL575k17h17_208 (ChainAt.cons partL575k17h17_209 (ChainAt.cons partL575k17h17_210 (ChainAt.cons partL575k17h17_211 (chainL575k17h17_212)))))))))

private theorem chainL575k17h17_190 : ChainAt false policyL575k17h17 17 17 76149 100693 115078 :=
  ChainAt.cons partL575k17h17_190 (ChainAt.cons partL575k17h17_191 (ChainAt.cons partL575k17h17_192 (chainL575k17h17_193)))

private theorem chainL575k17h17_145 : ChainAt false policyL575k17h17 17 17 80956 86308 115078 :=
  ChainAt.split (mid:=100693) (ChainAt.cons partL575k17h17_146 (ChainAt.cons partL575k17h17_147 (ChainAt.cons partL575k17h17_148 (ChainAt.cons partL575k17h17_149 (chainL575k17h17_150))))) (ChainAt.cons partL575k17h17_182 (ChainAt.cons partL575k17h17_183 (ChainAt.cons partL575k17h17_184 (ChainAt.cons partL575k17h17_185 (ChainAt.cons partL575k17h17_186 (ChainAt.cons partL575k17h17_187 (ChainAt.cons partL575k17h17_188 (ChainAt.cons partL575k17h17_189 (chainL575k17h17_190)))))))))

private theorem chainL575k17h17_77 : ChainAt false policyL575k17h17 17 17 84572 57539 115078 :=
  ChainAt.split (mid:=86308) (ChainAt.cons partL575k17h17_78 (ChainAt.cons partL575k17h17_79 (ChainAt.cons partL575k17h17_80 (ChainAt.cons partL575k17h17_81 (chainL575k17h17_82))))) (ChainAt.cons partL575k17h17_141 (ChainAt.cons partL575k17h17_142 (ChainAt.cons partL575k17h17_143 (ChainAt.cons partL575k17h17_144 (chainL575k17h17_145)))))

private theorem chainL575k17h17_22 : ChainAt false policyL575k17h17 17 17 89395 0 115078 :=
  ChainAt.split (mid:=57539) (ChainAt.cons partL575k17h17_23 (ChainAt.cons partL575k17h17_24 (ChainAt.cons partL575k17h17_25 (ChainAt.cons partL575k17h17_26 (chainL575k17h17_27))))) (ChainAt.cons partL575k17h17_73 (ChainAt.cons partL575k17h17_74 (ChainAt.cons partL575k17h17_75 (ChainAt.cons partL575k17h17_76 (chainL575k17h17_77)))))

private theorem partL575k17h17_213 : entry false policyL575k17h17 17 17 101835 97693 4 1106427 115078 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_214 : entry false policyL575k17h17 17 17 97693 94740 4 1067595 115078 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_215 : entry false policyL575k17h17 17 17 94740 92467 4 1038769 115078 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_216 : entry false policyL575k17h17 17 17 92467 90784 4 1015857 115078 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_217 : entry false policyL575k17h17 17 17 90784 89557 4 998451 115078 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_218 : entry false policyL575k17h17 17 17 89557 88685 4 985505 115078 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_219 : entry false policyL575k17h17 17 17 88685 88065 4 976169 115078 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_220 : entry false policyL575k17h17 17 17 88065 87659 4 969459 115078 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_221 : entry false policyL575k17h17 17 17 87659 87028 4 965031 115078 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_222 : entry false policyL575k17h17 17 17 87028 86554 4 958095 115078 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_223 : entry false policyL575k17h17 17 17 86554 86230 4 952843 115078 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_224 : entry false policyL575k17h17 17 17 86230 85967 4 949229 115078 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_226 : entry false policyL575k17h17 17 17 85967 83745 4 946283 115078 152529 = true := by
  decide +kernel

private theorem partL575k17h17_227 : entry false policyL575k17h17 17 17 83745 82404 4 920885 115078 152529 = true := by
  decide +kernel

private theorem partL575k17h17_228 : entry false policyL575k17h17 17 17 82404 81576 4 905093 115078 152529 = true := by
  decide +kernel

private theorem partL575k17h17_229 : entry false policyL575k17h17 17 17 81576 81041 4 895155 115078 152529 = true := by
  decide +kernel

private theorem partL575k17h17_230 : entry false policyL575k17h17 17 17 81041 80715 4 888651 115078 152529 = true := by
  decide +kernel

private theorem partL575k17h17_232 : entry false policyL575k17h17 17 17 80715 79320 4 884657 115078 133803 = true := by
  decide +kernel

private theorem partL575k17h17_233 : entry false policyL575k17h17 17 17 79320 78068 5 867283 115078 133803 = true := by
  decide +kernel

private theorem partL575k17h17_234 : entry false policyL575k17h17 17 17 78068 76832 5 851273 115078 133803 = true := by
  decide +kernel

private theorem partL575k17h17_235 : entry false policyL575k17h17 17 17 76832 75735 5 835049 115078 133803 = true := by
  decide +kernel

private theorem partL575k17h17_236 : entry false policyL575k17h17 17 17 75735 74617 5 820275 115078 133803 = true := by
  decide +kernel

private theorem partL575k17h17_237 : entry false policyL575k17h17 17 17 74617 73645 5 804825 115078 133803 = true := by
  decide +kernel

private theorem partL575k17h17_238 : entry false policyL575k17h17 17 17 73645 72704 5 791043 115078 133803 = true := by
  decide +kernel

private theorem partL575k17h17_239 : entry false policyL575k17h17 17 17 72704 71825 5 777369 115078 133803 = true := by
  decide +kernel

private theorem partL575k17h17_240 : entry false policyL575k17h17 17 17 71825 70664 5 764279 115078 133803 = true := by
  decide +kernel

private theorem partL575k17h17_241 : entry false policyL575k17h17 17 17 70664 69519 5 746475 115078 133803 = true := by
  decide +kernel

private theorem partL575k17h17_242 : entry false policyL575k17h17 17 17 69519 68318 5 728291 115078 133803 = true := by
  decide +kernel

private theorem partL575k17h17_243 : entry false policyL575k17h17 17 17 68318 67064 5 708469 115078 133803 = true := by
  decide +kernel

private theorem partL575k17h17_244 : entry false policyL575k17h17 17 17 67064 65597 4 365717052562 115078 133803 = true := by
  decide +kernel

private theorem partL575k17h17_245 : entry false policyL575k17h17 17 17 65597 63294 4 371611031774 115078 133803 = true := by
  decide +kernel

private theorem partL575k17h17_246 : entry false policyL575k17h17 17 17 63294 59423 4 380898995422 115078 133803 = true := by
  decide +kernel

private theorem partL575k17h17_247 : entry false policyL575k17h17 17 17 59423 50936 4 396610918576 115078 133803 = true := by
  decide +kernel

private theorem chainL575k17h17_248 : ChainAt false policyL575k17h17 17 17 50936 115078 133803 :=
  ChainAt.close (by decide +kernel : min 133803 (Maple.exteriorCost 50936) < 115078)

private theorem chainL575k17h17_237 : ChainAt false policyL575k17h17 17 17 74617 115078 133803 :=
  ChainAt.cons partL575k17h17_237 (ChainAt.cons partL575k17h17_238 (ChainAt.cons partL575k17h17_239 (ChainAt.cons partL575k17h17_240 (ChainAt.cons partL575k17h17_241 (ChainAt.cons partL575k17h17_242 (ChainAt.cons partL575k17h17_243 (ChainAt.cons partL575k17h17_244 (ChainAt.cons partL575k17h17_245 (ChainAt.cons partL575k17h17_246 (ChainAt.cons partL575k17h17_247 (chainL575k17h17_248)))))))))))

private theorem partL575k17h17_249 : entry false policyL575k17h17 17 17 80715 77497 5 812069 133803 152529 = true := by
  decide +kernel

private theorem partL575k17h17_250 : entry false policyL575k17h17 17 17 77497 73985 5 762179 133803 152529 = true := by
  decide +kernel

private theorem partL575k17h17_251 : entry false policyL575k17h17 17 17 73985 70032 5 701175 133803 152529 = true := by
  decide +kernel

private theorem partL575k17h17_252 : entry false policyL575k17h17 17 17 70032 64803 5 619975 133803 152529 = true := by
  decide +kernel

private theorem partL575k17h17_253 : entry false policyL575k17h17 17 17 64803 55574 5 466149 133803 152529 = true := by
  decide +kernel

private theorem chainL575k17h17_254 : ChainAt false policyL575k17h17 17 17 55574 133803 152529 :=
  ChainAt.close (by decide +kernel : min 152529 (Maple.exteriorCost 55574) < 133803)

private theorem chainL575k17h17_231 : ChainAt false policyL575k17h17 17 17 80715 115078 152529 :=
  ChainAt.split (mid:=133803) (ChainAt.cons partL575k17h17_232 (ChainAt.cons partL575k17h17_233 (ChainAt.cons partL575k17h17_234 (ChainAt.cons partL575k17h17_235 (ChainAt.cons partL575k17h17_236 (chainL575k17h17_237)))))) (ChainAt.cons partL575k17h17_249 (ChainAt.cons partL575k17h17_250 (ChainAt.cons partL575k17h17_251 (ChainAt.cons partL575k17h17_252 (ChainAt.cons partL575k17h17_253 (chainL575k17h17_254))))))

private theorem partL575k17h17_255 : entry false policyL575k17h17 17 17 85967 81734 5 806867 152529 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_256 : entry false policyL575k17h17 17 17 81734 76115 5 733509 152529 1000000 = true := by
  decide +kernel

private theorem partL575k17h17_257 : entry false policyL575k17h17 17 17 76115 67352 5 609681 152529 1000000 = true := by
  decide +kernel

private theorem chainL575k17h17_258 : ChainAt false policyL575k17h17 17 17 67352 152529 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 67352) < 152529)

private theorem chainL575k17h17_225 : ChainAt false policyL575k17h17 17 17 85967 115078 1000000 :=
  ChainAt.split (mid:=152529) (ChainAt.cons partL575k17h17_226 (ChainAt.cons partL575k17h17_227 (ChainAt.cons partL575k17h17_228 (ChainAt.cons partL575k17h17_229 (ChainAt.cons partL575k17h17_230 (chainL575k17h17_231)))))) (ChainAt.cons partL575k17h17_255 (ChainAt.cons partL575k17h17_256 (ChainAt.cons partL575k17h17_257 (chainL575k17h17_258))))

private theorem chainL575k17h17_223 : ChainAt false policyL575k17h17 17 17 86554 115078 1000000 :=
  ChainAt.cons partL575k17h17_223 (ChainAt.cons partL575k17h17_224 (chainL575k17h17_225))

private theorem chainL575k17h17_16 : ChainAt false policyL575k17h17 17 17 101835 0 1000000 :=
  ChainAt.split (mid:=115078) (ChainAt.cons partL575k17h17_17 (ChainAt.cons partL575k17h17_18 (ChainAt.cons partL575k17h17_19 (ChainAt.cons partL575k17h17_20 (ChainAt.cons partL575k17h17_21 (chainL575k17h17_22)))))) (ChainAt.cons partL575k17h17_213 (ChainAt.cons partL575k17h17_214 (ChainAt.cons partL575k17h17_215 (ChainAt.cons partL575k17h17_216 (ChainAt.cons partL575k17h17_217 (ChainAt.cons partL575k17h17_218 (ChainAt.cons partL575k17h17_219 (ChainAt.cons partL575k17h17_220 (ChainAt.cons partL575k17h17_221 (ChainAt.cons partL575k17h17_222 (chainL575k17h17_223)))))))))))

private theorem chainL575k17h17_13 : ChainAt false policyL575k17h17 17 17 102872 0 1000000 :=
  ChainAt.cons partL575k17h17_13 (ChainAt.cons partL575k17h17_14 (ChainAt.cons partL575k17h17_15 (chainL575k17h17_16)))

private theorem coverL575k17h17 : Covers false policyL575k17h17 17 17 :=
  ChainAt.cons partL575k17h17_0 (ChainAt.cons partL575k17h17_1 (ChainAt.cons partL575k17h17_2 (ChainAt.cons partL575k17h17_3 (ChainAt.cons partL575k17h17_4 (ChainAt.cons partL575k17h17_5 (ChainAt.cons partL575k17h17_6 (ChainAt.cons partL575k17h17_7 (ChainAt.cons partL575k17h17_8 (ChainAt.cons partL575k17h17_9 (ChainAt.cons partL575k17h17_10 (ChainAt.cons partL575k17h17_11 (ChainAt.cons partL575k17h17_12 (chainL575k17h17_13)))))))))))))

theorem rangeL575k17h17 : Section 575 576 17 17 :=
  section_of (p:=10055) (u:=103050) (P:=40735) coverL575k17h17 tollL575k17h17 gainL575k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
