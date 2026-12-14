module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS740k18h18 : Mid.Policy := ⟨740, 799, 8, 5, 9197, 98896, false⟩

private theorem gainS740k18h18 : WorstPoint.Gram.checkGain true 18 46417 740 60 = true := by
  decide +kernel

private theorem tollS740k18h18 : WorstPoint.hitToll policyS740k18h18 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS740k18h18_0 : entry true policyS740k18h18 18 18 254000 139759 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_1 : entry true policyS740k18h18 18 18 139759 118126 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_2 : entry true policyS740k18h18 18 18 118126 101914 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_3 : entry true policyS740k18h18 18 18 101914 92683 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_4 : entry true policyS740k18h18 18 18 92683 86760 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_5 : entry true policyS740k18h18 18 18 86760 82873 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_6 : entry true policyS740k18h18 18 18 82873 80635 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_7 : entry true policyS740k18h18 18 18 80635 76768 5 1227261 0 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_8 : entry true policyS740k18h18 18 18 76768 73896 5 1153647 0 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_9 : entry true policyS740k18h18 18 18 73896 71781 5 1114649 0 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_10 : entry true policyS740k18h18 18 18 71781 70041 5 1089939 0 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_11 : entry true policyS740k18h18 18 18 70041 68853 5 1071369 0 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_12 : entry true policyS740k18h18 18 18 68853 67862 5 1059421 0 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_13 : entry true policyS740k18h18 18 18 67862 67194 5 1049843 0 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_14 : entry true policyS740k18h18 18 18 67194 66492 5 1043567 0 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_15 : entry true policyS740k18h18 18 18 66492 66036 5 1037115 0 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_16 : entry true policyS740k18h18 18 18 66036 65714 5 1033001 0 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_18 : entry true policyS740k18h18 18 18 65714 61577 5 1030129 0 70715 = true := by
  decide +kernel

private theorem partS740k18h18_19 : entry true policyS740k18h18 18 18 61577 59114 5 995391 0 70715 = true := by
  decide +kernel

private theorem partS740k18h18_20 : entry true policyS740k18h18 18 18 59114 57621 5 975337 0 70715 = true := by
  decide +kernel

private theorem partS740k18h18_21 : entry true policyS740k18h18 18 18 57621 56677 5 962977 0 70715 = true := by
  decide +kernel

private theorem partS740k18h18_22 : entry true policyS740k18h18 18 18 56677 56105 5 955079 0 70715 = true := by
  decide +kernel

private theorem partS740k18h18_23 : entry true policyS740k18h18 18 18 56105 55682 5 950261 0 70715 = true := by
  decide +kernel

private theorem partS740k18h18_24 : entry true policyS740k18h18 18 18 55682 55442 5 946683 0 70715 = true := by
  decide +kernel

private theorem partS740k18h18_26 : entry true policyS740k18h18 18 18 55442 53255 5 944647 0 35357 = true := by
  decide +kernel

private theorem partS740k18h18_27 : entry true policyS740k18h18 18 18 53255 51889 5 925883 0 35357 = true := by
  decide +kernel

private theorem partS740k18h18_28 : entry true policyS740k18h18 18 18 51889 50914 5 913969 0 35357 = true := by
  decide +kernel

private theorem partS740k18h18_29 : entry true policyS740k18h18 18 18 50914 50266 5 905367 0 35357 = true := by
  decide +kernel

private theorem partS740k18h18_30 : entry true policyS740k18h18 18 18 50266 49825 5 899605 0 35357 = true := by
  decide +kernel

private theorem partS740k18h18_31 : entry true policyS740k18h18 18 18 49825 49539 5 895663 0 35357 = true := by
  decide +kernel

private theorem partS740k18h18_32 : entry true policyS740k18h18 18 18 49539 49278 5 893097 0 35357 = true := by
  decide +kernel

private theorem partS740k18h18_34 : entry true policyS740k18h18 18 18 49278 47834 5 890747 0 17678 = true := by
  decide +kernel

private theorem partS740k18h18_35 : entry true policyS740k18h18 18 18 47834 46376 4 877640 0 17678 = true := by
  decide +kernel

private theorem partS740k18h18_36 : entry true policyS740k18h18 18 18 46376 43734 4 864204 0 17678 = true := by
  decide +kernel

private theorem partS740k18h18_37 : entry true policyS740k18h18 18 18 43734 38807 4 839308 0 17678 = true := by
  decide +kernel

private theorem partS740k18h18_38 : entry true policyS740k18h18 18 18 38807 29393 4 790780 0 17678 = true := by
  decide +kernel

private theorem partS740k18h18_39 : entry true policyS740k18h18 18 18 29393 10695 4 688576 0 17678 = true := by
  decide +kernel

private theorem partS740k18h18_40 : entry true policyS740k18h18 18 18 10695 0 2 416468 0 17678 = true := by
  decide +kernel

private theorem partS740k18h18_41 : entry true policyS740k18h18 18 18 49278 48606 5 890747 17678 35357 = true := by
  decide +kernel

private theorem partS740k18h18_42 : entry true policyS740k18h18 18 18 48606 48098 5 884673 17678 35357 = true := by
  decide +kernel

private theorem partS740k18h18_43 : entry true policyS740k18h18 18 18 48098 47549 4 880052 17678 35357 = true := by
  decide +kernel

private theorem partS740k18h18_44 : entry true policyS740k18h18 18 18 47549 46502 4 875030 17678 35357 = true := by
  decide +kernel

private theorem partS740k18h18_45 : entry true policyS740k18h18 18 18 46502 44619 4 865374 17678 35357 = true := by
  decide +kernel

private theorem partS740k18h18_46 : entry true policyS740k18h18 18 18 44619 41111 4 847730 17678 35357 = true := by
  decide +kernel

private theorem partS740k18h18_47 : entry true policyS740k18h18 18 18 41111 34411 4 813834 17678 35357 = true := by
  decide +kernel

private theorem partS740k18h18_48 : entry true policyS740k18h18 18 18 34411 21350 4 744810 17678 35357 = true := by
  decide +kernel

private theorem partS740k18h18_49 : entry true policyS740k18h18 18 18 21350 0 3 587266 17678 35357 = true := by
  decide +kernel

private theorem chainS740k18h18_48 : ChainAt true policyS740k18h18 18 18 34411 17678 35357 :=
  ChainAt.cons partS740k18h18_48 (ChainAt.endAt partS740k18h18_49)

private theorem chainS740k18h18_33 : ChainAt true policyS740k18h18 18 18 49278 0 35357 :=
  ChainAt.split (mid:=17678) (ChainAt.cons partS740k18h18_34 (ChainAt.cons partS740k18h18_35 (ChainAt.cons partS740k18h18_36 (ChainAt.cons partS740k18h18_37 (ChainAt.cons partS740k18h18_38 (ChainAt.cons partS740k18h18_39 (ChainAt.endAt partS740k18h18_40))))))) (ChainAt.cons partS740k18h18_41 (ChainAt.cons partS740k18h18_42 (ChainAt.cons partS740k18h18_43 (ChainAt.cons partS740k18h18_44 (ChainAt.cons partS740k18h18_45 (ChainAt.cons partS740k18h18_46 (ChainAt.cons partS740k18h18_47 (chainS740k18h18_48))))))))

private theorem chainS740k18h18_27 : ChainAt true policyS740k18h18 18 18 53255 0 35357 :=
  ChainAt.cons partS740k18h18_27 (ChainAt.cons partS740k18h18_28 (ChainAt.cons partS740k18h18_29 (ChainAt.cons partS740k18h18_30 (ChainAt.cons partS740k18h18_31 (ChainAt.cons partS740k18h18_32 (chainS740k18h18_33))))))

private theorem partS740k18h18_50 : entry true policyS740k18h18 18 18 55442 54629 5 944647 35357 70715 = true := by
  decide +kernel

private theorem partS740k18h18_51 : entry true policyS740k18h18 18 18 54629 54148 5 937715 35357 70715 = true := by
  decide +kernel

private theorem partS740k18h18_52 : entry true policyS740k18h18 18 18 54148 53854 5 933591 35357 70715 = true := by
  decide +kernel

private theorem partS740k18h18_53 : entry true policyS740k18h18 18 18 53854 53629 5 931061 35357 70715 = true := by
  decide +kernel

private theorem partS740k18h18_55 : entry true policyS740k18h18 18 18 53629 52242 5 929119 35357 53036 = true := by
  decide +kernel

private theorem partS740k18h18_56 : entry true policyS740k18h18 18 18 52242 51241 5 917063 35357 53036 = true := by
  decide +kernel

private theorem partS740k18h18_57 : entry true policyS740k18h18 18 18 51241 50506 5 908261 35357 53036 = true := by
  decide +kernel

private theorem partS740k18h18_58 : entry true policyS740k18h18 18 18 50506 49979 5 901743 35357 53036 = true := by
  decide +kernel

private theorem partS740k18h18_59 : entry true policyS740k18h18 18 18 49979 49615 5 897041 35357 53036 = true := by
  decide +kernel

private theorem partS740k18h18_60 : entry true policyS740k18h18 18 18 49615 49335 5 893779 35357 53036 = true := by
  decide +kernel

private theorem partS740k18h18_62 : entry true policyS740k18h18 18 18 49335 48344 5 891261 35357 44196 = true := by
  decide +kernel

private theorem partS740k18h18_63 : entry true policyS740k18h18 18 18 48344 47555 5 882293 35357 44196 = true := by
  decide +kernel

private theorem partS740k18h18_64 : entry true policyS740k18h18 18 18 47555 46411 4 875086 35357 44196 = true := by
  decide +kernel

private theorem partS740k18h18_65 : entry true policyS740k18h18 18 18 46411 44310 4 864530 35357 44196 = true := by
  decide +kernel

private theorem partS740k18h18_66 : entry true policyS740k18h18 18 18 44310 40355 4 844798 35357 44196 = true := by
  decide +kernel

private theorem partS740k18h18_67 : entry true policyS740k18h18 18 18 40355 32791 4 806344 35357 44196 = true := by
  decide +kernel

private theorem partS740k18h18_68 : entry true policyS740k18h18 18 18 32791 17836 4 727132 35357 44196 = true := by
  decide +kernel

private theorem partS740k18h18_69 : entry true policyS740k18h18 18 18 17836 0 3 537006 35357 44196 = true := by
  decide +kernel

private theorem chainS740k18h18_65 : ChainAt true policyS740k18h18 18 18 46411 35357 44196 :=
  ChainAt.cons partS740k18h18_65 (ChainAt.cons partS740k18h18_66 (ChainAt.cons partS740k18h18_67 (ChainAt.cons partS740k18h18_68 (ChainAt.endAt partS740k18h18_69))))

private theorem partS740k18h18_70 : entry true policyS740k18h18 18 18 49335 48451 5 891261 44196 53036 = true := by
  decide +kernel

private theorem partS740k18h18_71 : entry true policyS740k18h18 18 18 48451 47746 5 883265 44196 53036 = true := by
  decide +kernel

private theorem partS740k18h18_72 : entry true policyS740k18h18 18 18 47746 46908 4 876836 44196 53036 = true := by
  decide +kernel

private theorem partS740k18h18_73 : entry true policyS740k18h18 18 18 46908 45364 4 869132 44196 53036 = true := by
  decide +kernel

private theorem partS740k18h18_74 : entry true policyS740k18h18 18 18 45364 42451 4 854754 44196 53036 = true := by
  decide +kernel

private theorem partS740k18h18_75 : entry true policyS740k18h18 18 18 42451 36913 4 826946 44196 53036 = true := by
  decide +kernel

private theorem partS740k18h18_76 : entry true policyS740k18h18 18 18 36913 26129 4 771312 44196 53036 = true := by
  decide +kernel

private theorem partS740k18h18_77 : entry true policyS740k18h18 18 18 26129 3423 4 649380 44196 53036 = true := by
  decide +kernel

private theorem chainS740k18h18_78 : ChainAt true policyS740k18h18 18 18 3423 44196 53036 :=
  ChainAt.close (by decide +kernel : min 53036 (Maple.exteriorCost 3423) < 44196)

private theorem chainS740k18h18_73 : ChainAt true policyS740k18h18 18 18 46908 44196 53036 :=
  ChainAt.cons partS740k18h18_73 (ChainAt.cons partS740k18h18_74 (ChainAt.cons partS740k18h18_75 (ChainAt.cons partS740k18h18_76 (ChainAt.cons partS740k18h18_77 (chainS740k18h18_78)))))

private theorem chainS740k18h18_61 : ChainAt true policyS740k18h18 18 18 49335 35357 53036 :=
  ChainAt.split (mid:=44196) (ChainAt.cons partS740k18h18_62 (ChainAt.cons partS740k18h18_63 (ChainAt.cons partS740k18h18_64 (chainS740k18h18_65)))) (ChainAt.cons partS740k18h18_70 (ChainAt.cons partS740k18h18_71 (ChainAt.cons partS740k18h18_72 (chainS740k18h18_73))))

private theorem partS740k18h18_79 : entry true policyS740k18h18 18 18 53629 52598 5 929119 53036 70715 = true := by
  decide +kernel

private theorem partS740k18h18_80 : entry true policyS740k18h18 18 18 52598 51810 5 920173 53036 70715 = true := by
  decide +kernel

private theorem partS740k18h18_81 : entry true policyS740k18h18 18 18 51810 51207 5 913275 53036 70715 = true := by
  decide +kernel

private theorem partS740k18h18_82 : entry true policyS740k18h18 18 18 51207 50721 5 907961 53036 70715 = true := by
  decide +kernel

private theorem partS740k18h18_83 : entry true policyS740k18h18 18 18 50721 50349 5 903655 53036 70715 = true := by
  decide +kernel

private theorem partS740k18h18_84 : entry true policyS740k18h18 18 18 50349 50067 5 900345 53036 70715 = true := by
  decide +kernel

private theorem partS740k18h18_86 : entry true policyS740k18h18 18 18 50067 49055 5 897829 53036 61875 = true := by
  decide +kernel

private theorem partS740k18h18_87 : entry true policyS740k18h18 18 18 49055 48288 5 888737 53036 61875 = true := by
  decide +kernel

private theorem partS740k18h18_88 : entry true policyS740k18h18 18 18 48288 47662 5 881783 53036 61875 = true := by
  decide +kernel

private theorem partS740k18h18_89 : entry true policyS740k18h18 18 18 47662 46877 4 876066 53036 61875 = true := by
  decide +kernel

private theorem partS740k18h18_90 : entry true policyS740k18h18 18 18 46877 45400 4 868844 53036 61875 = true := by
  decide +kernel

private theorem partS740k18h18_91 : entry true policyS740k18h18 18 18 45400 42591 4 855092 53036 61875 = true := by
  decide +kernel

private theorem partS740k18h18_92 : entry true policyS740k18h18 18 18 42591 37235 4 828304 53036 61875 = true := by
  decide +kernel

private theorem partS740k18h18_93 : entry true policyS740k18h18 18 18 37235 26764 4 774656 53036 61875 = true := by
  decide +kernel

private theorem partS740k18h18_94 : entry true policyS740k18h18 18 18 26764 3852 4 657190 53036 61875 = true := by
  decide +kernel

private theorem chainS740k18h18_95 : ChainAt true policyS740k18h18 18 18 3852 53036 61875 :=
  ChainAt.close (by decide +kernel : min 61875 (Maple.exteriorCost 3852) < 53036)

private theorem chainS740k18h18_89 : ChainAt true policyS740k18h18 18 18 47662 53036 61875 :=
  ChainAt.cons partS740k18h18_89 (ChainAt.cons partS740k18h18_90 (ChainAt.cons partS740k18h18_91 (ChainAt.cons partS740k18h18_92 (ChainAt.cons partS740k18h18_93 (ChainAt.cons partS740k18h18_94 (chainS740k18h18_95))))))

private theorem partS740k18h18_96 : entry true policyS740k18h18 18 18 50067 49017 5 897829 61875 70715 = true := by
  decide +kernel

private theorem partS740k18h18_97 : entry true policyS740k18h18 18 18 49017 48193 5 888393 61875 70715 = true := by
  decide +kernel

private theorem partS740k18h18_98 : entry true policyS740k18h18 18 18 48193 47494 5 880919 61875 70715 = true := by
  decide +kernel

private theorem partS740k18h18_99 : entry true policyS740k18h18 18 18 47494 46600 4 874526 61875 70715 = true := by
  decide +kernel

private theorem partS740k18h18_100 : entry true policyS740k18h18 18 18 46600 44949 4 866282 61875 70715 = true := by
  decide +kernel

private theorem partS740k18h18_101 : entry true policyS740k18h18 18 18 44949 41769 4 850848 61875 70715 = true := by
  decide +kernel

private theorem partS740k18h18_102 : entry true policyS740k18h18 18 18 41769 35491 4 820300 61875 70715 = true := by
  decide +kernel

private theorem partS740k18h18_103 : entry true policyS740k18h18 18 18 35491 22563 4 756364 61875 70715 = true := by
  decide +kernel

private theorem chainS740k18h18_104 : ChainAt true policyS740k18h18 18 18 22563 61875 70715 :=
  ChainAt.close (by decide +kernel : min 70715 (Maple.exteriorCost 22563) < 61875)

private theorem chainS740k18h18_99 : ChainAt true policyS740k18h18 18 18 47494 61875 70715 :=
  ChainAt.cons partS740k18h18_99 (ChainAt.cons partS740k18h18_100 (ChainAt.cons partS740k18h18_101 (ChainAt.cons partS740k18h18_102 (ChainAt.cons partS740k18h18_103 (chainS740k18h18_104)))))

private theorem chainS740k18h18_85 : ChainAt true policyS740k18h18 18 18 50067 53036 70715 :=
  ChainAt.split (mid:=61875) (ChainAt.cons partS740k18h18_86 (ChainAt.cons partS740k18h18_87 (ChainAt.cons partS740k18h18_88 (chainS740k18h18_89)))) (ChainAt.cons partS740k18h18_96 (ChainAt.cons partS740k18h18_97 (ChainAt.cons partS740k18h18_98 (chainS740k18h18_99))))

private theorem chainS740k18h18_54 : ChainAt true policyS740k18h18 18 18 53629 35357 70715 :=
  ChainAt.split (mid:=53036) (ChainAt.cons partS740k18h18_55 (ChainAt.cons partS740k18h18_56 (ChainAt.cons partS740k18h18_57 (ChainAt.cons partS740k18h18_58 (ChainAt.cons partS740k18h18_59 (ChainAt.cons partS740k18h18_60 (chainS740k18h18_61))))))) (ChainAt.cons partS740k18h18_79 (ChainAt.cons partS740k18h18_80 (ChainAt.cons partS740k18h18_81 (ChainAt.cons partS740k18h18_82 (ChainAt.cons partS740k18h18_83 (ChainAt.cons partS740k18h18_84 (chainS740k18h18_85)))))))

private theorem chainS740k18h18_51 : ChainAt true policyS740k18h18 18 18 54629 35357 70715 :=
  ChainAt.cons partS740k18h18_51 (ChainAt.cons partS740k18h18_52 (ChainAt.cons partS740k18h18_53 (chainS740k18h18_54)))

private theorem chainS740k18h18_25 : ChainAt true policyS740k18h18 18 18 55442 0 70715 :=
  ChainAt.split (mid:=35357) (ChainAt.cons partS740k18h18_26 (chainS740k18h18_27)) (ChainAt.cons partS740k18h18_50 (chainS740k18h18_51))

private theorem partS740k18h18_105 : entry true policyS740k18h18 18 18 65714 64085 5 1030129 70715 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_106 : entry true policyS740k18h18 18 18 64085 62770 5 1016001 70715 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_107 : entry true policyS740k18h18 18 18 62770 61786 5 1005043 70715 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_108 : entry true policyS740k18h18 18 18 61786 61016 5 997073 70715 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_109 : entry true policyS740k18h18 18 18 61016 60469 5 990859 70715 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_110 : entry true policyS740k18h18 18 18 60469 59848 5 986419 70715 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_111 : entry true policyS740k18h18 18 18 59848 59374 5 981357 70715 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_112 : entry true policyS740k18h18 18 18 59374 58999 5 977473 70715 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_113 : entry true policyS740k18h18 18 18 58999 58731 5 974391 70715 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_114 : entry true policyS740k18h18 18 18 58731 58506 5 972181 70715 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_115 : entry true policyS740k18h18 18 18 58506 58267 5 970323 70715 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_117 : entry true policyS740k18h18 18 18 58267 56519 5 968345 70715 97484 = true := by
  decide +kernel

private theorem partS740k18h18_118 : entry true policyS740k18h18 18 18 56519 55370 5 953751 70715 97484 = true := by
  decide +kernel

private theorem partS740k18h18_119 : entry true policyS740k18h18 18 18 55370 54483 5 944035 70715 97484 = true := by
  decide +kernel

private theorem partS740k18h18_120 : entry true policyS740k18h18 18 18 54483 53899 5 936465 70715 97484 = true := by
  decide +kernel

private theorem partS740k18h18_121 : entry true policyS740k18h18 18 18 53899 53441 5 931449 70715 97484 = true := by
  decide +kernel

private theorem partS740k18h18_122 : entry true policyS740k18h18 18 18 53441 53095 5 927495 70715 97484 = true := by
  decide +kernel

private theorem partS740k18h18_123 : entry true policyS740k18h18 18 18 53095 52792 5 924497 70715 97484 = true := by
  decide +kernel

private theorem partS740k18h18_124 : entry true policyS740k18h18 18 18 52792 52534 5 921863 70715 97484 = true := by
  decide +kernel

private theorem partS740k18h18_126 : entry true policyS740k18h18 18 18 52534 51283 5 919613 70715 84099 = true := by
  decide +kernel

private theorem partS740k18h18_127 : entry true policyS740k18h18 18 18 51283 50230 5 908633 70715 84099 = true := by
  decide +kernel

private theorem partS740k18h18_128 : entry true policyS740k18h18 18 18 50230 49368 5 899285 70715 84099 = true := by
  decide +kernel

private theorem partS740k18h18_129 : entry true policyS740k18h18 18 18 49368 48650 5 891559 70715 84099 = true := by
  decide +kernel

private theorem partS740k18h18_130 : entry true policyS740k18h18 18 18 48650 48008 5 885071 70715 84099 = true := by
  decide +kernel

private theorem partS740k18h18_131 : entry true policyS740k18h18 18 18 48008 47504 5 879231 70715 84099 = true := by
  decide +kernel

private theorem partS740k18h18_132 : entry true policyS740k18h18 18 18 47504 46792 4 874618 70715 84099 = true := by
  decide +kernel

private theorem partS740k18h18_133 : entry true policyS740k18h18 18 18 46792 45455 4 868060 70715 84099 = true := by
  decide +kernel

private theorem partS740k18h18_134 : entry true policyS740k18h18 18 18 45455 42860 4 855608 70715 84099 = true := by
  decide +kernel

private theorem partS740k18h18_135 : entry true policyS740k18h18 18 18 42860 37753 4 830908 70715 84099 = true := by
  decide +kernel

private theorem partS740k18h18_136 : entry true policyS740k18h18 18 18 37753 26538 5 780006 70715 84099 = true := by
  decide +kernel

private theorem chainS740k18h18_137 : ChainAt true policyS740k18h18 18 18 26538 70715 84099 :=
  ChainAt.close (by decide +kernel : min 84099 (Maple.exteriorCost 26538) < 70715)

private theorem chainS740k18h18_128 : ChainAt true policyS740k18h18 18 18 50230 70715 84099 :=
  ChainAt.cons partS740k18h18_128 (ChainAt.cons partS740k18h18_129 (ChainAt.cons partS740k18h18_130 (ChainAt.cons partS740k18h18_131 (ChainAt.cons partS740k18h18_132 (ChainAt.cons partS740k18h18_133 (ChainAt.cons partS740k18h18_134 (ChainAt.cons partS740k18h18_135 (ChainAt.cons partS740k18h18_136 (chainS740k18h18_137)))))))))

private theorem partS740k18h18_138 : entry true policyS740k18h18 18 18 52534 50701 5 919613 84099 97484 = true := by
  decide +kernel

private theorem partS740k18h18_139 : entry true policyS740k18h18 18 18 50701 49047 5 903477 84099 97484 = true := by
  decide +kernel

private theorem partS740k18h18_140 : entry true policyS740k18h18 18 18 49047 47489 5 888665 84099 97484 = true := by
  decide +kernel

private theorem partS740k18h18_141 : entry true policyS740k18h18 18 18 47489 45886 5 874481 84099 97484 = true := by
  decide +kernel

private theorem partS740k18h18_142 : entry true policyS740k18h18 18 18 45886 42657 5 859642 84099 97484 = true := by
  decide +kernel

private theorem partS740k18h18_143 : entry true policyS740k18h18 18 18 42657 35047 5 828944 84099 97484 = true := by
  decide +kernel

private theorem chainS740k18h18_144 : ChainAt true policyS740k18h18 18 18 35047 84099 97484 :=
  ChainAt.close (by decide +kernel : min 97484 (Maple.exteriorCost 35047) < 84099)

private theorem chainS740k18h18_140 : ChainAt true policyS740k18h18 18 18 49047 84099 97484 :=
  ChainAt.cons partS740k18h18_140 (ChainAt.cons partS740k18h18_141 (ChainAt.cons partS740k18h18_142 (ChainAt.cons partS740k18h18_143 (chainS740k18h18_144))))

private theorem chainS740k18h18_125 : ChainAt true policyS740k18h18 18 18 52534 70715 97484 :=
  ChainAt.split (mid:=84099) (ChainAt.cons partS740k18h18_126 (ChainAt.cons partS740k18h18_127 (chainS740k18h18_128))) (ChainAt.cons partS740k18h18_138 (ChainAt.cons partS740k18h18_139 (chainS740k18h18_140)))

private theorem partS740k18h18_145 : entry true policyS740k18h18 18 18 58267 55814 5 968345 97484 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_146 : entry true policyS740k18h18 18 18 55814 53385 5 947801 97484 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_147 : entry true policyS740k18h18 18 18 53385 50615 5 927009 97484 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_148 : entry true policyS740k18h18 18 18 50615 47134 5 902713 97484 1000000 = true := by
  decide +kernel

private theorem partS740k18h18_149 : entry true policyS740k18h18 18 18 47134 42280 5 871217 97484 1000000 = true := by
  decide +kernel

private theorem chainS740k18h18_150 : ChainAt true policyS740k18h18 18 18 42280 97484 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 42280) < 97484)

private theorem chainS740k18h18_116 : ChainAt true policyS740k18h18 18 18 58267 70715 1000000 :=
  ChainAt.split (mid:=97484) (ChainAt.cons partS740k18h18_117 (ChainAt.cons partS740k18h18_118 (ChainAt.cons partS740k18h18_119 (ChainAt.cons partS740k18h18_120 (ChainAt.cons partS740k18h18_121 (ChainAt.cons partS740k18h18_122 (ChainAt.cons partS740k18h18_123 (ChainAt.cons partS740k18h18_124 (chainS740k18h18_125))))))))) (ChainAt.cons partS740k18h18_145 (ChainAt.cons partS740k18h18_146 (ChainAt.cons partS740k18h18_147 (ChainAt.cons partS740k18h18_148 (ChainAt.cons partS740k18h18_149 (chainS740k18h18_150))))))

private theorem chainS740k18h18_114 : ChainAt true policyS740k18h18 18 18 58731 70715 1000000 :=
  ChainAt.cons partS740k18h18_114 (ChainAt.cons partS740k18h18_115 (chainS740k18h18_116))

private theorem chainS740k18h18_17 : ChainAt true policyS740k18h18 18 18 65714 0 1000000 :=
  ChainAt.split (mid:=70715) (ChainAt.cons partS740k18h18_18 (ChainAt.cons partS740k18h18_19 (ChainAt.cons partS740k18h18_20 (ChainAt.cons partS740k18h18_21 (ChainAt.cons partS740k18h18_22 (ChainAt.cons partS740k18h18_23 (ChainAt.cons partS740k18h18_24 (chainS740k18h18_25)))))))) (ChainAt.cons partS740k18h18_105 (ChainAt.cons partS740k18h18_106 (ChainAt.cons partS740k18h18_107 (ChainAt.cons partS740k18h18_108 (ChainAt.cons partS740k18h18_109 (ChainAt.cons partS740k18h18_110 (ChainAt.cons partS740k18h18_111 (ChainAt.cons partS740k18h18_112 (ChainAt.cons partS740k18h18_113 (chainS740k18h18_114))))))))))

private theorem chainS740k18h18_13 : ChainAt true policyS740k18h18 18 18 67862 0 1000000 :=
  ChainAt.cons partS740k18h18_13 (ChainAt.cons partS740k18h18_14 (ChainAt.cons partS740k18h18_15 (ChainAt.cons partS740k18h18_16 (chainS740k18h18_17))))

private theorem coverS740k18h18 : Covers true policyS740k18h18 18 18 :=
  ChainAt.cons partS740k18h18_0 (ChainAt.cons partS740k18h18_1 (ChainAt.cons partS740k18h18_2 (ChainAt.cons partS740k18h18_3 (ChainAt.cons partS740k18h18_4 (ChainAt.cons partS740k18h18_5 (ChainAt.cons partS740k18h18_6 (ChainAt.cons partS740k18h18_7 (ChainAt.cons partS740k18h18_8 (ChainAt.cons partS740k18h18_9 (ChainAt.cons partS740k18h18_10 (ChainAt.cons partS740k18h18_11 (ChainAt.cons partS740k18h18_12 (chainS740k18h18_13)))))))))))))

theorem rangeS740k18h18 : Section true 740 799 18 18 :=
  section_of (p:=9197) (u:=98896) (P:=46417) coverS740k18h18 tollS740k18h18 gainS740k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
