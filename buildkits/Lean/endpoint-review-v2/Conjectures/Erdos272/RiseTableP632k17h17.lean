module

public import Conjectures.Erdos272.RiseForceChain

/-! Refined column bounds for boards 632 to 646, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP632k17h17 : Mid.Policy := ⟨632, 646, 8, 5, 9788, 97944, false⟩

private theorem gainP632k17h17 : WorstPoint.Gram.checkGain false 17 36065 632 15 = true := by
  decide +kernel

private theorem tollP632k17h17 : WorstPoint.hitToll policyP632k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP632k17h17_0 : entry false policyP632k17h17 17 17 254000 154319 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_1 : entry false policyP632k17h17 17 17 154319 128957 4 1574541 0 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_2 : entry false policyP632k17h17 17 17 128957 115379 4 1439625 0 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_3 : entry false policyP632k17h17 17 17 115379 100401 4 1361901 0 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_4 : entry false policyP632k17h17 17 17 100401 89808 4 1270647 0 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_5 : entry false policyP632k17h17 17 17 89808 82723 4 1201921 0 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_6 : entry false policyP632k17h17 17 17 82723 77981 4 1153667 0 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_7 : entry false policyP632k17h17 17 17 77981 74667 4 1120205 0 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_8 : entry false policyP632k17h17 17 17 74667 72548 4 1096213 0 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_9 : entry false policyP632k17h17 17 17 72548 71146 4 1080591 0 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_10 : entry false policyP632k17h17 17 17 71146 70225 4 1070131 0 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_11 : entry false policyP632k17h17 17 17 70225 69683 4 1063203 0 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_12 : entry false policyP632k17h17 17 17 69683 69281 4 1059103 0 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_13 : entry false policyP632k17h17 17 17 69281 69050 4 1056053 0 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_15 : entry false policyP632k17h17 17 17 69050 64846 4 1054297 0 74618 = true := by
  decide +kernel

private theorem partP632k17h17_16 : entry false policyP632k17h17 17 17 64846 62580 4 1021797 0 74618 = true := by
  decide +kernel

private theorem partP632k17h17_17 : entry false policyP632k17h17 17 17 62580 61304 4 1003841 0 74618 = true := by
  decide +kernel

private theorem partP632k17h17_18 : entry false policyP632k17h17 17 17 61304 60653 4 993587 0 74618 = true := by
  decide +kernel

private theorem partP632k17h17_19 : entry false policyP632k17h17 17 17 60653 60290 4 988315 0 74618 = true := by
  decide +kernel

private theorem partP632k17h17_21 : entry false policyP632k17h17 17 17 60290 57987 4 985363 0 37309 = true := by
  decide +kernel

private theorem partP632k17h17_22 : entry false policyP632k17h17 17 17 57987 56673 4 966421 0 37309 = true := by
  decide +kernel

private theorem partP632k17h17_23 : entry false policyP632k17h17 17 17 56673 55982 4 955445 0 37309 = true := by
  decide +kernel

private theorem partP632k17h17_24 : entry false policyP632k17h17 17 17 55982 55651 4 949623 0 37309 = true := by
  decide +kernel

private theorem partP632k17h17_26 : entry false policyP632k17h17 17 17 55651 54269 4 946821 0 18654 = true := by
  decide +kernel

private theorem partP632k17h17_27 : entry false policyP632k17h17 17 17 54269 53495 4 935031 0 18654 = true := by
  decide +kernel

private theorem partP632k17h17_28 : entry false policyP632k17h17 17 17 53495 52992 5 928361 0 18654 = true := by
  decide +kernel

private theorem partP632k17h17_29 : entry false policyP632k17h17 17 17 52992 52641 5 924001 0 18654 = true := by
  decide +kernel

private theorem partP632k17h17_30 : entry false policyP632k17h17 17 17 52641 52373 5 920947 0 18654 = true := by
  decide +kernel

private theorem partP632k17h17_31 : entry false policyP632k17h17 17 17 52373 52125 5 918607 0 18654 = true := by
  decide +kernel

private theorem partP632k17h17_33 : entry false policyP632k17h17 17 17 52125 51284 5 916439 0 9327 = true := by
  decide +kernel

private theorem partP632k17h17_34 : entry false policyP632k17h17 17 17 51284 50641 5 909041 0 9327 = true := by
  decide +kernel

private theorem partP632k17h17_35 : entry false policyP632k17h17 17 17 50641 50137 5 903345 0 9327 = true := by
  decide +kernel

private theorem partP632k17h17_36 : entry false policyP632k17h17 17 17 50137 49765 5 898853 0 9327 = true := by
  decide +kernel

private theorem partP632k17h17_37 : entry false policyP632k17h17 17 17 49765 49500 5 895525 0 9327 = true := by
  decide +kernel

private theorem partP632k17h17_39 : entry false policyP632k17h17 17 17 49500 48953 5 893145 0 4663 = true := by
  decide +kernel

private theorem partP632k17h17_40 : entry false policyP632k17h17 17 17 48953 48321 4 888214 0 4663 = true := by
  decide +kernel

private theorem partP632k17h17_41 : entry false policyP632k17h17 17 17 48321 47098 4 882482 0 4663 = true := by
  decide +kernel

private theorem partP632k17h17_42 : entry false policyP632k17h17 17 17 47098 44749 4 871284 0 4663 = true := by
  decide +kernel

private theorem partP632k17h17_43 : entry false policyP632k17h17 17 17 44749 40278 4 849360 0 4663 = true := by
  decide +kernel

private theorem partP632k17h17_44 : entry false policyP632k17h17 17 17 40278 31543 4 805976 0 4663 = true := by
  decide +kernel

private theorem partP632k17h17_45 : entry false policyP632k17h17 17 17 31543 14092 4 713614 0 4663 = true := by
  decide +kernel

private theorem partP632k17h17_46 : entry false policyP632k17h17 17 17 14092 0 2 478040 0 4663 = true := by
  decide +kernel

private theorem chainP632k17h17_41 : ChainAt false policyP632k17h17 17 17 48321 0 4663 :=
  ChainAt.cons partP632k17h17_41 (ChainAt.cons partP632k17h17_42 (ChainAt.cons partP632k17h17_43 (ChainAt.cons partP632k17h17_44 (ChainAt.cons partP632k17h17_45 (ChainAt.endAt partP632k17h17_46)))))

private theorem partP632k17h17_47 : entry false policyP632k17h17 17 17 49500 48890 5 881311 4663 9327 = true := by
  decide +kernel

private theorem partP632k17h17_48 : entry false policyP632k17h17 17 17 48890 48095 4 875674 4663 9327 = true := by
  decide +kernel

private theorem partP632k17h17_49 : entry false policyP632k17h17 17 17 48095 46552 4 868274 4663 9327 = true := by
  decide +kernel

private theorem partP632k17h17_50 : entry false policyP632k17h17 17 17 46552 43594 4 853726 4663 9327 = true := by
  decide +kernel

private theorem partP632k17h17_51 : entry false policyP632k17h17 17 17 43594 37918 4 825108 4663 9327 = true := by
  decide +kernel

private theorem partP632k17h17_52 : entry false policyP632k17h17 17 17 37918 26768 4 767160 4663 9327 = true := by
  decide +kernel

private theorem partP632k17h17_53 : entry false policyP632k17h17 17 17 26768 4127 4 637884 4663 9327 = true := by
  decide +kernel

private theorem partP632k17h17_54 : entry false policyP632k17h17 17 17 4127 0 2 182276 4663 9327 = true := by
  decide +kernel

private theorem chainP632k17h17_49 : ChainAt false policyP632k17h17 17 17 48095 4663 9327 :=
  ChainAt.cons partP632k17h17_49 (ChainAt.cons partP632k17h17_50 (ChainAt.cons partP632k17h17_51 (ChainAt.cons partP632k17h17_52 (ChainAt.cons partP632k17h17_53 (ChainAt.endAt partP632k17h17_54)))))

private theorem chainP632k17h17_38 : ChainAt false policyP632k17h17 17 17 49500 0 9327 :=
  ChainAt.split (mid:=4663) (ChainAt.cons partP632k17h17_39 (ChainAt.cons partP632k17h17_40 (chainP632k17h17_41))) (ChainAt.cons partP632k17h17_47 (ChainAt.cons partP632k17h17_48 (chainP632k17h17_49)))

private theorem partP632k17h17_55 : entry false policyP632k17h17 17 17 52125 51143 5 893483 9327 18654 = true := by
  decide +kernel

private theorem partP632k17h17_56 : entry false policyP632k17h17 17 17 51143 50377 5 884421 9327 18654 = true := by
  decide +kernel

private theorem partP632k17h17_57 : entry false policyP632k17h17 17 17 50377 49803 5 877289 9327 18654 = true := by
  decide +kernel

private theorem partP632k17h17_58 : entry false policyP632k17h17 17 17 49803 49368 5 871903 9327 18654 = true := by
  decide +kernel

private theorem partP632k17h17_59 : entry false policyP632k17h17 17 17 49368 49046 5 867799 9327 18654 = true := by
  decide +kernel

private theorem partP632k17h17_60 : entry false policyP632k17h17 17 17 49046 48531 4 864748 9327 18654 = true := by
  decide +kernel

private theorem partP632k17h17_61 : entry false policyP632k17h17 17 17 48531 47575 4 859846 9327 18654 = true := by
  decide +kernel

private theorem partP632k17h17_62 : entry false policyP632k17h17 17 17 47575 45722 4 850668 9327 18654 = true := by
  decide +kernel

private theorem partP632k17h17_63 : entry false policyP632k17h17 17 17 45722 42178 4 832586 9327 18654 = true := by
  decide +kernel

private theorem partP632k17h17_64 : entry false policyP632k17h17 17 17 42178 35329 4 796826 9327 18654 = true := by
  decide +kernel

private theorem partP632k17h17_65 : entry false policyP632k17h17 17 17 35329 21769 4 722566 9327 18654 = true := by
  decide +kernel

private theorem partP632k17h17_66 : entry false policyP632k17h17 17 17 21769 0 3 545340 9327 18654 = true := by
  decide +kernel

private theorem chainP632k17h17_63 : ChainAt false policyP632k17h17 17 17 45722 9327 18654 :=
  ChainAt.cons partP632k17h17_63 (ChainAt.cons partP632k17h17_64 (ChainAt.cons partP632k17h17_65 (ChainAt.endAt partP632k17h17_66)))

private theorem chainP632k17h17_32 : ChainAt false policyP632k17h17 17 17 52125 0 18654 :=
  ChainAt.split (mid:=9327) (ChainAt.cons partP632k17h17_33 (ChainAt.cons partP632k17h17_34 (ChainAt.cons partP632k17h17_35 (ChainAt.cons partP632k17h17_36 (ChainAt.cons partP632k17h17_37 (chainP632k17h17_38)))))) (ChainAt.cons partP632k17h17_55 (ChainAt.cons partP632k17h17_56 (ChainAt.cons partP632k17h17_57 (ChainAt.cons partP632k17h17_58 (ChainAt.cons partP632k17h17_59 (ChainAt.cons partP632k17h17_60 (ChainAt.cons partP632k17h17_61 (ChainAt.cons partP632k17h17_62 (chainP632k17h17_63)))))))))

private theorem chainP632k17h17_27 : ChainAt false policyP632k17h17 17 17 54269 0 18654 :=
  ChainAt.cons partP632k17h17_27 (ChainAt.cons partP632k17h17_28 (ChainAt.cons partP632k17h17_29 (ChainAt.cons partP632k17h17_30 (ChainAt.cons partP632k17h17_31 (chainP632k17h17_32)))))

private theorem partP632k17h17_67 : entry false policyP632k17h17 17 17 55651 54431 5 902239 18654 37309 = true := by
  decide +kernel

private theorem partP632k17h17_68 : entry false policyP632k17h17 17 17 54431 53466 5 890837 18654 37309 = true := by
  decide +kernel

private theorem partP632k17h17_69 : entry false policyP632k17h17 17 17 53466 52744 5 881709 18654 37309 = true := by
  decide +kernel

private theorem partP632k17h17_70 : entry false policyP632k17h17 17 17 52744 52182 5 874815 18654 37309 = true := by
  decide +kernel

private theorem partP632k17h17_71 : entry false policyP632k17h17 17 17 52182 51718 5 869407 18654 37309 = true := by
  decide +kernel

private theorem partP632k17h17_72 : entry false policyP632k17h17 17 17 51718 51345 5 864917 18654 37309 = true := by
  decide +kernel

private theorem partP632k17h17_73 : entry false policyP632k17h17 17 17 51345 51063 5 861291 18654 37309 = true := by
  decide +kernel

private theorem partP632k17h17_74 : entry false policyP632k17h17 17 17 51063 50826 5 858537 18654 37309 = true := by
  decide +kernel

private theorem partP632k17h17_76 : entry false policyP632k17h17 17 17 50826 49845 5 856215 18654 27981 = true := by
  decide +kernel

private theorem partP632k17h17_77 : entry false policyP632k17h17 17 17 49845 49109 5 846537 18654 27981 = true := by
  decide +kernel

private theorem partP632k17h17_78 : entry false policyP632k17h17 17 17 49109 48344 4 839198 18654 27981 = true := by
  decide +kernel

private theorem partP632k17h17_79 : entry false policyP632k17h17 17 17 48344 46871 4 831498 18654 27981 = true := by
  decide +kernel

private theorem partP632k17h17_80 : entry false policyP632k17h17 17 17 46871 44062 4 816458 18654 27981 = true := by
  decide +kernel

private theorem partP632k17h17_81 : entry false policyP632k17h17 17 17 44062 38672 4 786936 18654 27981 = true := by
  decide +kernel

private theorem partP632k17h17_82 : entry false policyP632k17h17 17 17 38672 28101 4 726740 18654 27981 = true := by
  decide +kernel

private theorem partP632k17h17_83 : entry false policyP632k17h17 17 17 28101 6598 4 589850 18654 27981 = true := by
  decide +kernel

private theorem chainP632k17h17_84 : ChainAt false policyP632k17h17 17 17 6598 18654 27981 :=
  ChainAt.close (by decide +kernel : min 27981 (Maple.exteriorCost 6598) < 18654)

private theorem chainP632k17h17_82 : ChainAt false policyP632k17h17 17 17 38672 18654 27981 :=
  ChainAt.cons partP632k17h17_82 (ChainAt.cons partP632k17h17_83 (chainP632k17h17_84))

private theorem partP632k17h17_85 : entry false policyP632k17h17 17 17 50826 49470 5 828905 27981 37309 = true := by
  decide +kernel

private theorem partP632k17h17_86 : entry false policyP632k17h17 17 17 49470 48418 5 814679 27981 37309 = true := by
  decide +kernel

private theorem partP632k17h17_87 : entry false policyP632k17h17 17 17 48418 46699 4 803456 27981 37309 = true := by
  decide +kernel

private theorem partP632k17h17_88 : entry false policyP632k17h17 17 17 46699 43364 4 784744 27981 37309 = true := by
  decide +kernel

private theorem partP632k17h17_89 : entry false policyP632k17h17 17 17 43364 36928 4 746992 27981 37309 = true := by
  decide +kernel

private theorem partP632k17h17_90 : entry false policyP632k17h17 17 17 36928 24198 4 667548 27981 37309 = true := by
  decide +kernel

private theorem partP632k17h17_91 : entry false policyP632k17h17 17 17 24198 0 4 467148 27981 37309 = true := by
  decide +kernel

private theorem chainP632k17h17_75 : ChainAt false policyP632k17h17 17 17 50826 18654 37309 :=
  ChainAt.split (mid:=27981) (ChainAt.cons partP632k17h17_76 (ChainAt.cons partP632k17h17_77 (ChainAt.cons partP632k17h17_78 (ChainAt.cons partP632k17h17_79 (ChainAt.cons partP632k17h17_80 (ChainAt.cons partP632k17h17_81 (chainP632k17h17_82))))))) (ChainAt.cons partP632k17h17_85 (ChainAt.cons partP632k17h17_86 (ChainAt.cons partP632k17h17_87 (ChainAt.cons partP632k17h17_88 (ChainAt.cons partP632k17h17_89 (ChainAt.cons partP632k17h17_90 (ChainAt.endAt partP632k17h17_91)))))))

private theorem chainP632k17h17_68 : ChainAt false policyP632k17h17 17 17 54431 18654 37309 :=
  ChainAt.cons partP632k17h17_68 (ChainAt.cons partP632k17h17_69 (ChainAt.cons partP632k17h17_70 (ChainAt.cons partP632k17h17_71 (ChainAt.cons partP632k17h17_72 (ChainAt.cons partP632k17h17_73 (ChainAt.cons partP632k17h17_74 (chainP632k17h17_75)))))))

private theorem chainP632k17h17_25 : ChainAt false policyP632k17h17 17 17 55651 0 37309 :=
  ChainAt.split (mid:=18654) (ChainAt.cons partP632k17h17_26 (chainP632k17h17_27)) (ChainAt.cons partP632k17h17_67 (chainP632k17h17_68))

private theorem partP632k17h17_92 : entry false policyP632k17h17 17 17 60290 58266 4 897415 37309 74618 = true := by
  decide +kernel

private theorem partP632k17h17_93 : entry false policyP632k17h17 17 17 58266 57117 4 877415 37309 74618 = true := by
  decide +kernel

private theorem partP632k17h17_94 : entry false policyP632k17h17 17 17 57117 56370 4 865835 37309 74618 = true := by
  decide +kernel

private theorem partP632k17h17_95 : entry false policyP632k17h17 17 17 56370 55722 5 858215 37309 74618 = true := by
  decide +kernel

private theorem partP632k17h17_96 : entry false policyP632k17h17 17 17 55722 55219 5 851543 37309 74618 = true := by
  decide +kernel

private theorem partP632k17h17_97 : entry false policyP632k17h17 17 17 55219 54812 5 846325 37309 74618 = true := by
  decide +kernel

private theorem partP632k17h17_98 : entry false policyP632k17h17 17 17 54812 54488 5 842077 37309 74618 = true := by
  decide +kernel

private theorem partP632k17h17_99 : entry false policyP632k17h17 17 17 54488 54248 5 838677 37309 74618 = true := by
  decide +kernel

private theorem partP632k17h17_101 : entry false policyP632k17h17 17 17 54248 52698 5 836149 37309 55963 = true := by
  decide +kernel

private theorem partP632k17h17_102 : entry false policyP632k17h17 17 17 52698 51443 5 819617 37309 55963 = true := by
  decide +kernel

private theorem partP632k17h17_103 : entry false policyP632k17h17 17 17 51443 50413 5 805957 37309 55963 = true := by
  decide +kernel

private theorem partP632k17h17_104 : entry false policyP632k17h17 17 17 50413 49538 5 794551 37309 55963 = true := by
  decide +kernel

private theorem partP632k17h17_105 : entry false policyP632k17h17 17 17 49538 48814 5 784717 37309 55963 = true := by
  decide +kernel

private theorem partP632k17h17_106 : entry false policyP632k17h17 17 17 48814 47669 4 776474 37309 55963 = true := by
  decide +kernel

private theorem partP632k17h17_107 : entry false policyP632k17h17 17 17 47669 45457 4 763238 37309 55963 = true := by
  decide +kernel

private theorem partP632k17h17_108 : entry false policyP632k17h17 17 17 45457 41158 4 736916 37309 55963 = true := by
  decide +kernel

private theorem partP632k17h17_109 : entry false policyP632k17h17 17 17 41158 32663 4 682488 37309 55963 = true := by
  decide +kernel

private theorem partP632k17h17_110 : entry false policyP632k17h17 17 17 32663 15410 4 557094 37309 55963 = true := by
  decide +kernel

private theorem chainP632k17h17_111 : ChainAt false policyP632k17h17 17 17 15410 37309 55963 :=
  ChainAt.close (by decide +kernel : min 55963 (Maple.exteriorCost 15410) < 37309)

private theorem partP632k17h17_112 : entry false policyP632k17h17 17 17 54248 51547 5 772997 55963 74618 = true := by
  decide +kernel

private theorem partP632k17h17_113 : entry false policyP632k17h17 17 17 51547 49162 5 739287 55963 74618 = true := by
  decide +kernel

private theorem partP632k17h17_114 : entry false policyP632k17h17 17 17 49162 47047 5 707931 55963 74618 = true := by
  decide +kernel

private theorem partP632k17h17_115 : entry false policyP632k17h17 17 17 47047 43053 4 678666 55963 74618 = true := by
  decide +kernel

private theorem partP632k17h17_116 : entry false policyP632k17h17 17 17 43053 35134 4 618786 55963 74618 = true := by
  decide +kernel

private theorem partP632k17h17_117 : entry false policyP632k17h17 17 17 35134 18489 4 471452 55963 74618 = true := by
  decide +kernel

private theorem chainP632k17h17_118 : ChainAt false policyP632k17h17 17 17 18489 55963 74618 :=
  ChainAt.close (by decide +kernel : min 74618 (Maple.exteriorCost 18489) < 55963)

private theorem chainP632k17h17_100 : ChainAt false policyP632k17h17 17 17 54248 37309 74618 :=
  ChainAt.split (mid:=55963) (ChainAt.cons partP632k17h17_101 (ChainAt.cons partP632k17h17_102 (ChainAt.cons partP632k17h17_103 (ChainAt.cons partP632k17h17_104 (ChainAt.cons partP632k17h17_105 (ChainAt.cons partP632k17h17_106 (ChainAt.cons partP632k17h17_107 (ChainAt.cons partP632k17h17_108 (ChainAt.cons partP632k17h17_109 (ChainAt.cons partP632k17h17_110 (chainP632k17h17_111))))))))))) (ChainAt.cons partP632k17h17_112 (ChainAt.cons partP632k17h17_113 (ChainAt.cons partP632k17h17_114 (ChainAt.cons partP632k17h17_115 (ChainAt.cons partP632k17h17_116 (ChainAt.cons partP632k17h17_117 (chainP632k17h17_118)))))))

private theorem chainP632k17h17_98 : ChainAt false policyP632k17h17 17 17 54812 37309 74618 :=
  ChainAt.cons partP632k17h17_98 (ChainAt.cons partP632k17h17_99 (chainP632k17h17_100))

private theorem chainP632k17h17_20 : ChainAt false policyP632k17h17 17 17 60290 0 74618 :=
  ChainAt.split (mid:=37309) (ChainAt.cons partP632k17h17_21 (ChainAt.cons partP632k17h17_22 (ChainAt.cons partP632k17h17_23 (ChainAt.cons partP632k17h17_24 (chainP632k17h17_25))))) (ChainAt.cons partP632k17h17_92 (ChainAt.cons partP632k17h17_93 (ChainAt.cons partP632k17h17_94 (ChainAt.cons partP632k17h17_95 (ChainAt.cons partP632k17h17_96 (ChainAt.cons partP632k17h17_97 (chainP632k17h17_98)))))))

private theorem partP632k17h17_119 : entry false policyP632k17h17 17 17 69050 64952 4 880537 74618 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_120 : entry false policyP632k17h17 17 17 64952 61907 4 834023 74618 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_121 : entry false policyP632k17h17 17 17 61907 59478 5 797295 74618 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_122 : entry false policyP632k17h17 17 17 59478 56947 5 766421 74618 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_123 : entry false policyP632k17h17 17 17 56947 54156 5 732507 74618 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_124 : entry false policyP632k17h17 17 17 54156 51060 5 692645 74618 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_125 : entry false policyP632k17h17 17 17 51060 47416 5 644665 74618 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_126 : entry false policyP632k17h17 17 17 47416 42425 4 581370 74618 1000000 = true := by
  decide +kernel

private theorem partP632k17h17_127 : entry false policyP632k17h17 17 17 42425 31190 4 475124 74618 1000000 = true := by
  decide +kernel

private theorem chainP632k17h17_128 : ChainAt false policyP632k17h17 17 17 31190 74618 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 31190) < 74618)

private theorem chainP632k17h17_14 : ChainAt false policyP632k17h17 17 17 69050 0 1000000 :=
  ChainAt.split (mid:=74618) (ChainAt.cons partP632k17h17_15 (ChainAt.cons partP632k17h17_16 (ChainAt.cons partP632k17h17_17 (ChainAt.cons partP632k17h17_18 (ChainAt.cons partP632k17h17_19 (chainP632k17h17_20)))))) (ChainAt.cons partP632k17h17_119 (ChainAt.cons partP632k17h17_120 (ChainAt.cons partP632k17h17_121 (ChainAt.cons partP632k17h17_122 (ChainAt.cons partP632k17h17_123 (ChainAt.cons partP632k17h17_124 (ChainAt.cons partP632k17h17_125 (ChainAt.cons partP632k17h17_126 (ChainAt.cons partP632k17h17_127 (chainP632k17h17_128))))))))))

private theorem chainP632k17h17_13 : ChainAt false policyP632k17h17 17 17 69281 0 1000000 :=
  ChainAt.cons partP632k17h17_13 (chainP632k17h17_14)

private theorem coverP632k17h17 : Covers false policyP632k17h17 17 17 :=
  ChainAt.cons partP632k17h17_0 (ChainAt.cons partP632k17h17_1 (ChainAt.cons partP632k17h17_2 (ChainAt.cons partP632k17h17_3 (ChainAt.cons partP632k17h17_4 (ChainAt.cons partP632k17h17_5 (ChainAt.cons partP632k17h17_6 (ChainAt.cons partP632k17h17_7 (ChainAt.cons partP632k17h17_8 (ChainAt.cons partP632k17h17_9 (ChainAt.cons partP632k17h17_10 (ChainAt.cons partP632k17h17_11 (ChainAt.cons partP632k17h17_12 (chainP632k17h17_13)))))))))))))

theorem rangeP632k17h17 : Section false 632 646 17 17 :=
  section_of (p:=9788) (u:=97944) (P:=36065) coverP632k17h17 tollP632k17h17 gainP632k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseForceCheck
