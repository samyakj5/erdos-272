module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 604 to 617, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP604k17h17 : Mid.Policy := ⟨604, 617, 8, 5, 9799, 98232, false⟩

private theorem gainP604k17h17 : WorstPoint.Gram.checkGain false 17 35390 604 14 = true := by
  decide +kernel

private theorem tollP604k17h17 : WorstPoint.crestToll policyP604k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP604k17h17_0 : entry false policyP604k17h17 17 17 254000 160282 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_1 : entry false policyP604k17h17 17 17 160282 134689 4 1604921 0 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_2 : entry false policyP604k17h17 17 17 134689 120892 4 1471513 0 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_3 : entry false policyP604k17h17 17 17 120892 107792 4 1394293 0 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_4 : entry false policyP604k17h17 17 17 107792 97621 4 1316779 0 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_5 : entry false policyP604k17h17 17 17 97621 90981 4 1253287 0 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_6 : entry false policyP604k17h17 17 17 90981 86550 4 1210035 0 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_7 : entry false policyP604k17h17 17 17 86550 83697 4 1180287 0 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_8 : entry false policyP604k17h17 17 17 83697 81927 4 1160729 0 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_9 : entry false policyP604k17h17 17 17 81927 80510 4 1148427 0 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_10 : entry false policyP604k17h17 17 17 80510 79612 4 1138483 0 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_11 : entry false policyP604k17h17 17 17 79612 79064 4 1132135 0 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_12 : entry false policyP604k17h17 17 17 79064 78687 4 1128245 0 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_13 : entry false policyP604k17h17 17 17 78687 78458 4 1125561 0 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_15 : entry false policyP604k17h17 17 17 78458 73630 4 1123927 0 85824 = true := by
  decide +kernel

private theorem partP604k17h17_16 : entry false policyP604k17h17 17 17 73630 71194 4 1088905 0 85824 = true := by
  decide +kernel

private theorem partP604k17h17_17 : entry false policyP604k17h17 17 17 71194 69881 4 1070801 0 85824 = true := by
  decide +kernel

private theorem partP604k17h17_18 : entry false policyP604k17h17 17 17 69881 69239 4 1060913 0 85824 = true := by
  decide +kernel

private theorem partP604k17h17_19 : entry false policyP604k17h17 17 17 69239 68930 4 1056045 0 85824 = true := by
  decide +kernel

private theorem partP604k17h17_21 : entry false policyP604k17h17 17 17 68930 66367 4 1053693 0 42912 = true := by
  decide +kernel

private theorem partP604k17h17_22 : entry false policyP604k17h17 17 17 66367 65035 4 1033983 0 42912 = true := by
  decide +kernel

private theorem partP604k17h17_23 : entry false policyP604k17h17 17 17 65035 64274 4 1023591 0 42912 = true := by
  decide +kernel

private theorem partP604k17h17_24 : entry false policyP604k17h17 17 17 64274 63889 4 1017605 0 42912 = true := by
  decide +kernel

private theorem partP604k17h17_26 : entry false policyP604k17h17 17 17 63889 62325 4 1014563 0 21456 = true := by
  decide +kernel

private theorem partP604k17h17_27 : entry false policyP604k17h17 17 17 62325 60555 4 822187824296 0 21456 = true := by
  decide +kernel

private theorem partP604k17h17_28 : entry false policyP604k17h17 17 17 60555 57782 4 829879817706 0 21456 = true := by
  decide +kernel

private theorem partP604k17h17_29 : entry false policyP604k17h17 17 17 57782 53546 4 841997807022 0 21456 = true := by
  decide +kernel

private theorem partP604k17h17_30 : entry false policyP604k17h17 17 17 53546 46961 4 860665789776 0 21456 = true := by
  decide +kernel

private theorem partP604k17h17_31 : entry false policyP604k17h17 17 17 46961 36666 4 890073760402 0 21456 = true := by
  decide +kernel

private theorem partP604k17h17_32 : entry false policyP604k17h17 17 17 36666 20175 4 937053706498 0 21456 = true := by
  decide +kernel

private theorem partP604k17h17_33 : entry false policyP604k17h17 17 17 20175 0 3 571666 0 21456 = true := by
  decide +kernel

private theorem chainP604k17h17_27 : ChainAt false policyP604k17h17 17 17 62325 0 21456 :=
  ChainAt.cons partP604k17h17_27 (ChainAt.cons partP604k17h17_28 (ChainAt.cons partP604k17h17_29 (ChainAt.cons partP604k17h17_30 (ChainAt.cons partP604k17h17_31 (ChainAt.cons partP604k17h17_32 (ChainAt.endAt partP604k17h17_33))))))

private theorem partP604k17h17_34 : entry false policyP604k17h17 17 17 63889 62663 4 969689 21456 42912 = true := by
  decide +kernel

private theorem partP604k17h17_35 : entry false policyP604k17h17 17 17 62663 62032 4 959003 21456 42912 = true := by
  decide +kernel

private theorem partP604k17h17_36 : entry false policyP604k17h17 17 17 62032 61703 4 953455 21456 42912 = true := by
  decide +kernel

private theorem partP604k17h17_37 : entry false policyP604k17h17 17 17 61703 61214 4 742237692784 21456 42912 = true := by
  decide +kernel

private theorem partP604k17h17_38 : entry false policyP604k17h17 17 17 61214 60478 4 744333690542 21456 42912 = true := by
  decide +kernel

private theorem partP604k17h17_39 : entry false policyP604k17h17 17 17 60478 59301 4 747493687134 21456 42912 = true := by
  decide +kernel

private theorem partP604k17h17_40 : entry false policyP604k17h17 17 17 59301 57508 4 752557681594 21456 42912 = true := by
  decide +kernel

private theorem partP604k17h17_41 : entry false policyP604k17h17 17 17 57508 54828 4 760299672932 21456 42912 = true := by
  decide +kernel

private theorem partP604k17h17_42 : entry false policyP604k17h17 17 17 54828 50646 4 771929659446 21456 42912 = true := by
  decide +kernel

private theorem partP604k17h17_43 : entry false policyP604k17h17 17 17 50646 44262 4 790227636980 21456 42912 = true := by
  decide +kernel

private theorem partP604k17h17_44 : entry false policyP604k17h17 17 17 44262 34249 4 818521598690 21456 42912 = true := by
  decide +kernel

private theorem partP604k17h17_45 : entry false policyP604k17h17 17 17 34249 18031 4 661384 21456 42912 = true := by
  decide +kernel

private theorem partP604k17h17_46 : entry false policyP604k17h17 17 17 18031 0 3 390936 21456 42912 = true := by
  decide +kernel

private theorem chainP604k17h17_35 : ChainAt false policyP604k17h17 17 17 62663 21456 42912 :=
  ChainAt.cons partP604k17h17_35 (ChainAt.cons partP604k17h17_36 (ChainAt.cons partP604k17h17_37 (ChainAt.cons partP604k17h17_38 (ChainAt.cons partP604k17h17_39 (ChainAt.cons partP604k17h17_40 (ChainAt.cons partP604k17h17_41 (ChainAt.cons partP604k17h17_42 (ChainAt.cons partP604k17h17_43 (ChainAt.cons partP604k17h17_44 (ChainAt.cons partP604k17h17_45 (ChainAt.endAt partP604k17h17_46)))))))))))

private theorem chainP604k17h17_25 : ChainAt false policyP604k17h17 17 17 63889 0 42912 :=
  ChainAt.split (mid:=21456) (ChainAt.cons partP604k17h17_26 (chainP604k17h17_27)) (ChainAt.cons partP604k17h17_34 (chainP604k17h17_35))

private theorem partP604k17h17_47 : entry false policyP604k17h17 17 17 68930 66901 4 965093 42912 85824 = true := by
  decide +kernel

private theorem partP604k17h17_48 : entry false policyP604k17h17 17 17 66901 65785 4 946357 42912 85824 = true := by
  decide +kernel

private theorem partP604k17h17_49 : entry false policyP604k17h17 17 17 65785 65127 4 935875 42912 85824 = true := by
  decide +kernel

private theorem partP604k17h17_50 : entry false policyP604k17h17 17 17 65127 64760 4 929635 42912 85824 = true := by
  decide +kernel

private theorem partP604k17h17_52 : entry false policyP604k17h17 17 17 64760 63255 4 926133 42912 64368 = true := by
  decide +kernel

private theorem partP604k17h17_53 : entry false policyP604k17h17 17 17 63255 62424 4 911619 42912 64368 = true := by
  decide +kernel

private theorem partP604k17h17_54 : entry false policyP604k17h17 17 17 62424 61971 4 903495 42912 64368 = true := by
  decide +kernel

private theorem partP604k17h17_55 : entry false policyP604k17h17 17 17 61971 61658 5 899031 42912 64368 = true := by
  decide +kernel

private theorem partP604k17h17_56 : entry false policyP604k17h17 17 17 61658 61425 5 895933 42912 64368 = true := by
  decide +kernel

private theorem partP604k17h17_58 : entry false policyP604k17h17 17 17 61425 59520 4 661645555262 42912 53640 = true := by
  decide +kernel

private theorem partP604k17h17_59 : entry false policyP604k17h17 17 17 59520 56503 4 669723544162 42912 53640 = true := by
  decide +kernel

private theorem partP604k17h17_60 : entry false policyP604k17h17 17 17 56503 51804 4 682587525656 42912 53640 = true := by
  decide +kernel

private theorem partP604k17h17_61 : entry false policyP604k17h17 17 17 51804 44385 4 702803494230 42912 53640 = true := by
  decide +kernel

private theorem partP604k17h17_62 : entry false policyP604k17h17 17 17 44385 32482 4 735179436256 42912 53640 = true := by
  decide +kernel

private theorem partP604k17h17_63 : entry false policyP604k17h17 17 17 32482 12544 4 788363306394 42912 53640 = true := by
  decide +kernel

private theorem chainP604k17h17_64 : ChainAt false policyP604k17h17 17 17 12544 42912 53640 :=
  ChainAt.close (by decide +kernel : min 53640 (Maple.exteriorCost 12544) < 42912)

private theorem partP604k17h17_65 : entry false policyP604k17h17 17 17 61425 59803 5 862583 53640 64368 = true := by
  decide +kernel

private theorem partP604k17h17_66 : entry false policyP604k17h17 17 17 59803 57652 4 627905473022 53640 64368 = true := by
  decide +kernel

private theorem partP604k17h17_67 : entry false policyP604k17h17 17 17 57652 54305 4 637005458302 53640 64368 = true := by
  decide +kernel

private theorem partP604k17h17_68 : entry false policyP604k17h17 17 17 54305 49003 4 651251433806 53640 64368 = true := by
  decide +kernel

private theorem partP604k17h17_69 : entry false policyP604k17h17 17 17 49003 40504 4 674043390174 53640 64368 = true := by
  decide +kernel

private theorem partP604k17h17_70 : entry false policyP604k17h17 17 17 40504 26621 4 711177302022 53640 64368 = true := by
  decide +kernel

private theorem partP604k17h17_71 : entry false policyP604k17h17 17 17 26621 0 4 773526975558 53640 64368 = true := by
  decide +kernel

private theorem chainP604k17h17_57 : ChainAt false policyP604k17h17 17 17 61425 42912 64368 :=
  ChainAt.split (mid:=53640) (ChainAt.cons partP604k17h17_58 (ChainAt.cons partP604k17h17_59 (ChainAt.cons partP604k17h17_60 (ChainAt.cons partP604k17h17_61 (ChainAt.cons partP604k17h17_62 (ChainAt.cons partP604k17h17_63 (chainP604k17h17_64))))))) (ChainAt.cons partP604k17h17_65 (ChainAt.cons partP604k17h17_66 (ChainAt.cons partP604k17h17_67 (ChainAt.cons partP604k17h17_68 (ChainAt.cons partP604k17h17_69 (ChainAt.cons partP604k17h17_70 (ChainAt.endAt partP604k17h17_71)))))))

private theorem chainP604k17h17_53 : ChainAt false policyP604k17h17 17 17 63255 42912 64368 :=
  ChainAt.cons partP604k17h17_53 (ChainAt.cons partP604k17h17_54 (ChainAt.cons partP604k17h17_55 (ChainAt.cons partP604k17h17_56 (chainP604k17h17_57))))

private theorem partP604k17h17_72 : entry false policyP604k17h17 17 17 64760 62942 5 865589 64368 85824 = true := by
  decide +kernel

private theorem partP604k17h17_73 : entry false policyP604k17h17 17 17 62942 61481 5 845481 64368 85824 = true := by
  decide +kernel

private theorem partP604k17h17_74 : entry false policyP604k17h17 17 17 61481 60254 5 828901 64368 85824 = true := by
  decide +kernel

private theorem partP604k17h17_75 : entry false policyP604k17h17 17 17 60254 59080 5 814665 64368 85824 = true := by
  decide +kernel

private theorem partP604k17h17_76 : entry false policyP604k17h17 17 17 59080 58051 5 800761 64368 85824 = true := by
  decide +kernel

private theorem partP604k17h17_77 : entry false policyP604k17h17 17 17 58051 57229 5 788331 64368 85824 = true := by
  decide +kernel

private theorem partP604k17h17_78 : entry false policyP604k17h17 17 17 57229 56534 5 778231 64368 85824 = true := by
  decide +kernel

private theorem partP604k17h17_79 : entry false policyP604k17h17 17 17 56534 55906 5 769565 64368 85824 = true := by
  decide +kernel

private theorem partP604k17h17_80 : entry false policyP604k17h17 17 17 55906 55233 4 603915365546 64368 85824 = true := by
  decide +kernel

private theorem partP604k17h17_81 : entry false policyP604k17h17 17 17 55233 54182 4 606765359782 64368 85824 = true := by
  decide +kernel

private theorem partP604k17h17_82 : entry false policyP604k17h17 17 17 54182 52473 4 611223350544 64368 85824 = true := by
  decide +kernel

private theorem partP604k17h17_83 : entry false policyP604k17h17 17 17 52473 49750 4 618495334862 64368 85824 = true := by
  decide +kernel

private theorem partP604k17h17_84 : entry false policyP604k17h17 17 17 49750 45492 4 630139307938 64368 85824 = true := by
  decide +kernel

private theorem partP604k17h17_85 : entry false policyP604k17h17 17 17 45492 37976 4 611310 64368 85824 = true := by
  decide +kernel

private theorem partP604k17h17_86 : entry false policyP604k17h17 17 17 37976 22361 4 462770 64368 85824 = true := by
  decide +kernel

private theorem chainP604k17h17_87 : ChainAt false policyP604k17h17 17 17 22361 64368 85824 :=
  ChainAt.close (by decide +kernel : min 85824 (Maple.exteriorCost 22361) < 64368)

private theorem chainP604k17h17_73 : ChainAt false policyP604k17h17 17 17 62942 64368 85824 :=
  ChainAt.cons partP604k17h17_73 (ChainAt.cons partP604k17h17_74 (ChainAt.cons partP604k17h17_75 (ChainAt.cons partP604k17h17_76 (ChainAt.cons partP604k17h17_77 (ChainAt.cons partP604k17h17_78 (ChainAt.cons partP604k17h17_79 (ChainAt.cons partP604k17h17_80 (ChainAt.cons partP604k17h17_81 (ChainAt.cons partP604k17h17_82 (ChainAt.cons partP604k17h17_83 (ChainAt.cons partP604k17h17_84 (ChainAt.cons partP604k17h17_85 (ChainAt.cons partP604k17h17_86 (chainP604k17h17_87))))))))))))))

private theorem chainP604k17h17_51 : ChainAt false policyP604k17h17 17 17 64760 42912 85824 :=
  ChainAt.split (mid:=64368) (ChainAt.cons partP604k17h17_52 (chainP604k17h17_53)) (ChainAt.cons partP604k17h17_72 (chainP604k17h17_73))

private theorem chainP604k17h17_20 : ChainAt false policyP604k17h17 17 17 68930 0 85824 :=
  ChainAt.split (mid:=42912) (ChainAt.cons partP604k17h17_21 (ChainAt.cons partP604k17h17_22 (ChainAt.cons partP604k17h17_23 (ChainAt.cons partP604k17h17_24 (chainP604k17h17_25))))) (ChainAt.cons partP604k17h17_47 (ChainAt.cons partP604k17h17_48 (ChainAt.cons partP604k17h17_49 (ChainAt.cons partP604k17h17_50 (chainP604k17h17_51)))))

private theorem partP604k17h17_88 : entry false policyP604k17h17 17 17 78458 74369 4 948593 85824 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_89 : entry false policyP604k17h17 17 17 74369 71402 4 905075 85824 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_90 : entry false policyP604k17h17 17 17 71402 69187 4 871797 85824 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_91 : entry false policyP604k17h17 17 17 69187 67587 4 845879 85824 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_92 : entry false policyP604k17h17 17 17 67587 66384 4 826515 85824 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_93 : entry false policyP604k17h17 17 17 66384 65161 5 811567 85824 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_94 : entry false policyP604k17h17 17 17 65161 63864 5 796003 85824 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_95 : entry false policyP604k17h17 17 17 63864 62538 5 779059 85824 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_96 : entry false policyP604k17h17 17 17 62538 61096 5 761231 85824 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_97 : entry false policyP604k17h17 17 17 61096 59586 5 741205 85824 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_98 : entry false policyP604k17h17 17 17 59586 57799 5 719445 85824 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_99 : entry false policyP604k17h17 17 17 57799 55769 5 692513 85824 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_100 : entry false policyP604k17h17 17 17 55769 53431 5 660109 85824 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_101 : entry false policyP604k17h17 17 17 53431 50449 5 619871 85824 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_102 : entry false policyP604k17h17 17 17 50449 45643 4 562528 85824 1000000 = true := by
  decide +kernel

private theorem partP604k17h17_103 : entry false policyP604k17h17 17 17 45643 34558 4 566903012540 85824 1000000 = true := by
  decide +kernel

private theorem chainP604k17h17_104 : ChainAt false policyP604k17h17 17 17 34558 85824 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 34558) < 85824)

private theorem chainP604k17h17_100 : ChainAt false policyP604k17h17 17 17 55769 85824 1000000 :=
  ChainAt.cons partP604k17h17_100 (ChainAt.cons partP604k17h17_101 (ChainAt.cons partP604k17h17_102 (ChainAt.cons partP604k17h17_103 (chainP604k17h17_104))))

private theorem chainP604k17h17_14 : ChainAt false policyP604k17h17 17 17 78458 0 1000000 :=
  ChainAt.split (mid:=85824) (ChainAt.cons partP604k17h17_15 (ChainAt.cons partP604k17h17_16 (ChainAt.cons partP604k17h17_17 (ChainAt.cons partP604k17h17_18 (ChainAt.cons partP604k17h17_19 (chainP604k17h17_20)))))) (ChainAt.cons partP604k17h17_88 (ChainAt.cons partP604k17h17_89 (ChainAt.cons partP604k17h17_90 (ChainAt.cons partP604k17h17_91 (ChainAt.cons partP604k17h17_92 (ChainAt.cons partP604k17h17_93 (ChainAt.cons partP604k17h17_94 (ChainAt.cons partP604k17h17_95 (ChainAt.cons partP604k17h17_96 (ChainAt.cons partP604k17h17_97 (ChainAt.cons partP604k17h17_98 (ChainAt.cons partP604k17h17_99 (chainP604k17h17_100)))))))))))))

private theorem chainP604k17h17_13 : ChainAt false policyP604k17h17 17 17 78687 0 1000000 :=
  ChainAt.cons partP604k17h17_13 (chainP604k17h17_14)

private theorem coverP604k17h17 : Covers false policyP604k17h17 17 17 :=
  ChainAt.cons partP604k17h17_0 (ChainAt.cons partP604k17h17_1 (ChainAt.cons partP604k17h17_2 (ChainAt.cons partP604k17h17_3 (ChainAt.cons partP604k17h17_4 (ChainAt.cons partP604k17h17_5 (ChainAt.cons partP604k17h17_6 (ChainAt.cons partP604k17h17_7 (ChainAt.cons partP604k17h17_8 (ChainAt.cons partP604k17h17_9 (ChainAt.cons partP604k17h17_10 (ChainAt.cons partP604k17h17_11 (ChainAt.cons partP604k17h17_12 (chainP604k17h17_13)))))))))))))

theorem rangeP604k17h17 : Section false 604 617 17 17 :=
  section_of (p:=9799) (u:=98232) (P:=35390) coverP604k17h17 tollP604k17h17 gainP604k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
