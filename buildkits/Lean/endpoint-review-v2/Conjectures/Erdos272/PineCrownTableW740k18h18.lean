module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 747, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW740k18h18 : Mid.Policy := ⟨740, 747, 8, 5, 8524, 97516, false⟩

private theorem gainW740k18h18 : WorstPoint.Gram.checkGain false 18 39611 740 8 = true := by
  decide +kernel

private theorem tollW740k18h18 : WorstPoint.hitToll policyW740k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW740k18h18_0 : entry false policyW740k18h18 18 18 254000 134637 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_1 : entry false policyW740k18h18 18 18 134637 113196 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_2 : entry false policyW740k18h18 18 18 113196 96106 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_3 : entry false policyW740k18h18 18 18 96106 86652 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_4 : entry false policyW740k18h18 18 18 86652 81227 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_5 : entry false policyW740k18h18 18 18 81227 75988 4 1243885 0 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_6 : entry false policyW740k18h18 18 18 75988 72100 4 1142255 0 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_7 : entry false policyW740k18h18 18 18 72100 69340 5 1093501 0 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_8 : entry false policyW740k18h18 18 18 69340 67186 5 1064255 0 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_9 : entry false policyW740k18h18 18 18 67186 65436 5 1043493 0 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_10 : entry false policyW740k18h18 18 18 65436 64169 5 1027671 0 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_11 : entry false policyW740k18h18 18 18 64169 63219 5 1016713 0 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_12 : entry false policyW740k18h18 18 18 63219 62532 5 1008741 0 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_13 : entry false policyW740k18h18 18 18 62532 62080 5 1003099 0 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_14 : entry false policyW740k18h18 18 18 62080 61745 5 999437 0 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_15 : entry false policyW740k18h18 18 18 61745 61223 5 996743 0 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_16 : entry false policyW740k18h18 18 18 61223 60824 5 992533 0 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_17 : entry false policyW740k18h18 18 18 60824 60574 5 989303 0 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_19 : entry false policyW740k18h18 18 18 60574 56815 5 987273 0 64769 = true := by
  decide +kernel

private theorem partW740k18h18_20 : entry false policyW740k18h18 18 18 56815 54575 5 956237 0 64769 = true := by
  decide +kernel

private theorem partW740k18h18_21 : entry false policyW740k18h18 18 18 54575 53020 5 937253 0 64769 = true := by
  decide +kernel

private theorem partW740k18h18_22 : entry false policyW740k18h18 18 18 53020 51927 5 923845 0 64769 = true := by
  decide +kernel

private theorem partW740k18h18_23 : entry false policyW740k18h18 18 18 51927 51190 5 914301 0 64769 = true := by
  decide +kernel

private theorem partW740k18h18_24 : entry false policyW740k18h18 18 18 51190 50587 5 907811 0 64769 = true := by
  decide +kernel

private theorem partW740k18h18_25 : entry false policyW740k18h18 18 18 50587 50170 5 902465 0 64769 = true := by
  decide +kernel

private theorem partW740k18h18_26 : entry false policyW740k18h18 18 18 50170 49867 5 898749 0 64769 = true := by
  decide +kernel

private theorem partW740k18h18_28 : entry false policyW740k18h18 18 18 49867 47777 5 896039 0 32384 = true := by
  decide +kernel

private theorem partW740k18h18_29 : entry false policyW740k18h18 18 18 47777 46238 5 877121 0 32384 = true := by
  decide +kernel

private theorem partW740k18h18_30 : entry false policyW740k18h18 18 18 46238 45085 5 862923 0 32384 = true := by
  decide +kernel

private theorem partW740k18h18_31 : entry false policyW740k18h18 18 18 45085 44210 5 852131 0 32384 = true := by
  decide +kernel

private theorem partW740k18h18_32 : entry false policyW740k18h18 18 18 44210 43541 5 843849 0 32384 = true := by
  decide +kernel

private theorem partW740k18h18_33 : entry false policyW740k18h18 18 18 43541 43061 5 837461 0 32384 = true := by
  decide +kernel

private theorem partW740k18h18_34 : entry false policyW740k18h18 18 18 43061 42730 5 832847 0 32384 = true := by
  decide +kernel

private theorem partW740k18h18_35 : entry false policyW740k18h18 18 18 42730 42338 4 829650 0 32384 = true := by
  decide +kernel

private theorem partW740k18h18_36 : entry false policyW740k18h18 18 18 42338 41533 4 825848 0 32384 = true := by
  decide +kernel

private theorem partW740k18h18_37 : entry false policyW740k18h18 18 18 41533 39932 4 817986 0 32384 = true := by
  decide +kernel

private theorem partW740k18h18_38 : entry false policyW740k18h18 18 18 39932 36787 4 802120 0 32384 = true := by
  decide +kernel

private theorem partW740k18h18_39 : entry false policyW740k18h18 18 18 36787 30549 4 769998 0 32384 = true := by
  decide +kernel

private theorem partW740k18h18_40 : entry false policyW740k18h18 18 18 30549 17696 4 701932 0 32384 = true := by
  decide +kernel

private theorem partW740k18h18_41 : entry false policyW740k18h18 18 18 17696 0 3 534906 0 32384 = true := by
  decide +kernel

private theorem partW740k18h18_42 : entry false policyW740k18h18 18 18 49867 48913 5 896039 32384 64769 = true := by
  decide +kernel

private theorem partW740k18h18_43 : entry false policyW740k18h18 18 18 48913 48202 5 887453 32384 64769 = true := by
  decide +kernel

private theorem partW740k18h18_44 : entry false policyW740k18h18 18 18 48202 47541 5 881001 32384 64769 = true := by
  decide +kernel

private theorem partW740k18h18_45 : entry false policyW740k18h18 18 18 47541 47083 5 874957 32384 64769 = true := by
  decide +kernel

private theorem partW740k18h18_46 : entry false policyW740k18h18 18 18 47083 46777 5 870747 32384 64769 = true := by
  decide +kernel

private theorem partW740k18h18_47 : entry false policyW740k18h18 18 18 46777 46548 5 867921 32384 64769 = true := by
  decide +kernel

private theorem partW740k18h18_49 : entry false policyW740k18h18 18 18 46548 45181 5 865801 32384 48576 = true := by
  decide +kernel

private theorem partW740k18h18_50 : entry false policyW740k18h18 18 18 45181 44107 5 853035 32384 48576 = true := by
  decide +kernel

private theorem partW740k18h18_51 : entry false policyW740k18h18 18 18 44107 43267 5 842869 32384 48576 = true := by
  decide +kernel

private theorem partW740k18h18_52 : entry false policyW740k18h18 18 18 43267 42639 5 834831 32384 48576 = true := by
  decide +kernel

private theorem partW740k18h18_53 : entry false policyW740k18h18 18 18 42639 42201 5 828771 32384 48576 = true := by
  decide +kernel

private theorem partW740k18h18_54 : entry false policyW740k18h18 18 18 42201 41279 4 824516 32384 48576 = true := by
  decide +kernel

private theorem partW740k18h18_55 : entry false policyW740k18h18 18 18 41279 39453 4 815490 32384 48576 = true := by
  decide +kernel

private theorem partW740k18h18_56 : entry false policyW740k18h18 18 18 39453 35864 4 797312 32384 48576 = true := by
  decide +kernel

private theorem partW740k18h18_57 : entry false policyW740k18h18 18 18 35864 28628 4 760312 32384 48576 = true := by
  decide +kernel

private theorem partW740k18h18_58 : entry false policyW740k18h18 18 18 28628 13331 4 679594 32384 48576 = true := by
  decide +kernel

private theorem chainW740k18h18_59 : ChainAt false policyW740k18h18 18 18 13331 32384 48576 :=
  ChainAt.close (by decide +kernel : min 48576 (Maple.exteriorCost 13331) < 32384)

private theorem chainW740k18h18_55 : ChainAt false policyW740k18h18 18 18 41279 32384 48576 :=
  ChainAt.cons partW740k18h18_55 (ChainAt.cons partW740k18h18_56 (ChainAt.cons partW740k18h18_57 (ChainAt.cons partW740k18h18_58 (chainW740k18h18_59))))

private theorem partW740k18h18_60 : entry false policyW740k18h18 18 18 46548 45303 5 865801 48576 64769 = true := by
  decide +kernel

private theorem partW740k18h18_61 : entry false policyW740k18h18 18 18 45303 44293 5 854183 48576 64769 = true := by
  decide +kernel

private theorem partW740k18h18_62 : entry false policyW740k18h18 18 18 44293 43462 5 844639 48576 64769 = true := by
  decide +kernel

private theorem partW740k18h18_63 : entry false policyW740k18h18 18 18 43462 42814 5 836703 48576 64769 = true := by
  decide +kernel

private theorem partW740k18h18_64 : entry false policyW740k18h18 18 18 42814 42338 5 830463 48576 64769 = true := by
  decide +kernel

private theorem partW740k18h18_65 : entry false policyW740k18h18 18 18 42338 41783 4 825848 48576 64769 = true := by
  decide +kernel

private theorem partW740k18h18_66 : entry false policyW740k18h18 18 18 41783 40646 4 820436 48576 64769 = true := by
  decide +kernel

private theorem partW740k18h18_67 : entry false policyW740k18h18 18 18 40646 38366 4 809236 48576 64769 = true := by
  decide +kernel

private theorem partW740k18h18_68 : entry false policyW740k18h18 18 18 38366 33744 4 786290 48576 64769 = true := by
  decide +kernel

private theorem partW740k18h18_69 : entry false policyW740k18h18 18 18 33744 24047 4 737582 48576 64769 = true := by
  decide +kernel

private theorem partW740k18h18_70 : entry false policyW740k18h18 18 18 24047 1197 4 623084 48576 64769 = true := by
  decide +kernel

private theorem chainW740k18h18_71 : ChainAt false policyW740k18h18 18 18 1197 48576 64769 :=
  ChainAt.close (by decide +kernel : min 64769 (Maple.exteriorCost 1197) < 48576)

private theorem chainW740k18h18_66 : ChainAt false policyW740k18h18 18 18 41783 48576 64769 :=
  ChainAt.cons partW740k18h18_66 (ChainAt.cons partW740k18h18_67 (ChainAt.cons partW740k18h18_68 (ChainAt.cons partW740k18h18_69 (ChainAt.cons partW740k18h18_70 (chainW740k18h18_71)))))

private theorem chainW740k18h18_48 : ChainAt false policyW740k18h18 18 18 46548 32384 64769 :=
  ChainAt.split (mid:=48576) (ChainAt.cons partW740k18h18_49 (ChainAt.cons partW740k18h18_50 (ChainAt.cons partW740k18h18_51 (ChainAt.cons partW740k18h18_52 (ChainAt.cons partW740k18h18_53 (ChainAt.cons partW740k18h18_54 (chainW740k18h18_55))))))) (ChainAt.cons partW740k18h18_60 (ChainAt.cons partW740k18h18_61 (ChainAt.cons partW740k18h18_62 (ChainAt.cons partW740k18h18_63 (ChainAt.cons partW740k18h18_64 (ChainAt.cons partW740k18h18_65 (chainW740k18h18_66)))))))

private theorem chainW740k18h18_27 : ChainAt false policyW740k18h18 18 18 49867 0 64769 :=
  ChainAt.split (mid:=32384) (ChainAt.cons partW740k18h18_28 (ChainAt.cons partW740k18h18_29 (ChainAt.cons partW740k18h18_30 (ChainAt.cons partW740k18h18_31 (ChainAt.cons partW740k18h18_32 (ChainAt.cons partW740k18h18_33 (ChainAt.cons partW740k18h18_34 (ChainAt.cons partW740k18h18_35 (ChainAt.cons partW740k18h18_36 (ChainAt.cons partW740k18h18_37 (ChainAt.cons partW740k18h18_38 (ChainAt.cons partW740k18h18_39 (ChainAt.cons partW740k18h18_40 (ChainAt.endAt partW740k18h18_41)))))))))))))) (ChainAt.cons partW740k18h18_42 (ChainAt.cons partW740k18h18_43 (ChainAt.cons partW740k18h18_44 (ChainAt.cons partW740k18h18_45 (ChainAt.cons partW740k18h18_46 (ChainAt.cons partW740k18h18_47 (chainW740k18h18_48)))))))

private theorem partW740k18h18_72 : entry false policyW740k18h18 18 18 60574 58874 5 987273 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_73 : entry false policyW740k18h18 18 18 58874 57579 5 973361 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_74 : entry false policyW740k18h18 18 18 57579 56592 5 962627 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_75 : entry false policyW740k18h18 18 18 56592 55682 5 954365 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_76 : entry false policyW740k18h18 18 18 55682 54977 5 946683 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_77 : entry false policyW740k18h18 18 18 54977 54194 5 940689 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_78 : entry false policyW740k18h18 18 18 54194 53481 5 933987 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_79 : entry false policyW740k18h18 18 18 53481 52863 5 927841 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_80 : entry false policyW740k18h18 18 18 52863 52277 5 922481 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_81 : entry false policyW740k18h18 18 18 52277 51749 5 917369 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_82 : entry false policyW740k18h18 18 18 51749 51225 5 912739 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_83 : entry false policyW740k18h18 18 18 51225 50691 5 908119 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_84 : entry false policyW740k18h18 18 18 50691 50204 5 903389 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_85 : entry false policyW740k18h18 18 18 50204 49750 5 899051 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_86 : entry false policyW740k18h18 18 18 49750 49358 5 894991 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_87 : entry false policyW740k18h18 18 18 49358 48999 5 891469 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_88 : entry false policyW740k18h18 18 18 48999 48659 5 888231 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_89 : entry false policyW740k18h18 18 18 48659 48194 5 885153 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_90 : entry false policyW740k18h18 18 18 48194 47754 5 880927 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_91 : entry false policyW740k18h18 18 18 47754 47353 5 876909 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_92 : entry false policyW740k18h18 18 18 47353 46977 5 873231 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_93 : entry false policyW740k18h18 18 18 46977 46640 5 869769 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_94 : entry false policyW740k18h18 18 18 46640 46272 5 866653 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_95 : entry false policyW740k18h18 18 18 46272 45920 5 863239 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_96 : entry false policyW740k18h18 18 18 45920 45575 5 859961 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_97 : entry false policyW740k18h18 18 18 45575 45154 5 856735 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_98 : entry false policyW740k18h18 18 18 45154 44736 5 852781 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_99 : entry false policyW740k18h18 18 18 44736 44317 5 848837 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_100 : entry false policyW740k18h18 18 18 44317 43823 5 844867 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_101 : entry false policyW740k18h18 18 18 43823 43316 5 840159 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_102 : entry false policyW740k18h18 18 18 43316 42780 5 835301 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_103 : entry false policyW740k18h18 18 18 42780 42275 5 830135 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_104 : entry false policyW740k18h18 18 18 42275 41697 5 825237 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_105 : entry false policyW740k18h18 18 18 41697 40614 4 819594 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_106 : entry false policyW740k18h18 18 18 40614 38253 4 808918 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_107 : entry false policyW740k18h18 18 18 38253 32934 4 785136 64769 1000000 = true := by
  decide +kernel

private theorem partW740k18h18_108 : entry false policyW740k18h18 18 18 32934 20458 4 728710 64769 1000000 = true := by
  decide +kernel

private theorem chainW740k18h18_109 : ChainAt false policyW740k18h18 18 18 20458 64769 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 20458) < 64769)

private theorem chainW740k18h18_108 : ChainAt false policyW740k18h18 18 18 32934 64769 1000000 :=
  ChainAt.cons partW740k18h18_108 (chainW740k18h18_109)

private theorem chainW740k18h18_94 : ChainAt false policyW740k18h18 18 18 46640 64769 1000000 :=
  ChainAt.cons partW740k18h18_94 (ChainAt.cons partW740k18h18_95 (ChainAt.cons partW740k18h18_96 (ChainAt.cons partW740k18h18_97 (ChainAt.cons partW740k18h18_98 (ChainAt.cons partW740k18h18_99 (ChainAt.cons partW740k18h18_100 (ChainAt.cons partW740k18h18_101 (ChainAt.cons partW740k18h18_102 (ChainAt.cons partW740k18h18_103 (ChainAt.cons partW740k18h18_104 (ChainAt.cons partW740k18h18_105 (ChainAt.cons partW740k18h18_106 (ChainAt.cons partW740k18h18_107 (chainW740k18h18_108))))))))))))))

private theorem chainW740k18h18_80 : ChainAt false policyW740k18h18 18 18 52863 64769 1000000 :=
  ChainAt.cons partW740k18h18_80 (ChainAt.cons partW740k18h18_81 (ChainAt.cons partW740k18h18_82 (ChainAt.cons partW740k18h18_83 (ChainAt.cons partW740k18h18_84 (ChainAt.cons partW740k18h18_85 (ChainAt.cons partW740k18h18_86 (ChainAt.cons partW740k18h18_87 (ChainAt.cons partW740k18h18_88 (ChainAt.cons partW740k18h18_89 (ChainAt.cons partW740k18h18_90 (ChainAt.cons partW740k18h18_91 (ChainAt.cons partW740k18h18_92 (ChainAt.cons partW740k18h18_93 (chainW740k18h18_94))))))))))))))

private theorem chainW740k18h18_18 : ChainAt false policyW740k18h18 18 18 60574 0 1000000 :=
  ChainAt.split (mid:=64769) (ChainAt.cons partW740k18h18_19 (ChainAt.cons partW740k18h18_20 (ChainAt.cons partW740k18h18_21 (ChainAt.cons partW740k18h18_22 (ChainAt.cons partW740k18h18_23 (ChainAt.cons partW740k18h18_24 (ChainAt.cons partW740k18h18_25 (ChainAt.cons partW740k18h18_26 (chainW740k18h18_27))))))))) (ChainAt.cons partW740k18h18_72 (ChainAt.cons partW740k18h18_73 (ChainAt.cons partW740k18h18_74 (ChainAt.cons partW740k18h18_75 (ChainAt.cons partW740k18h18_76 (ChainAt.cons partW740k18h18_77 (ChainAt.cons partW740k18h18_78 (ChainAt.cons partW740k18h18_79 (chainW740k18h18_80)))))))))

private theorem chainW740k18h18_13 : ChainAt false policyW740k18h18 18 18 62532 0 1000000 :=
  ChainAt.cons partW740k18h18_13 (ChainAt.cons partW740k18h18_14 (ChainAt.cons partW740k18h18_15 (ChainAt.cons partW740k18h18_16 (ChainAt.cons partW740k18h18_17 (chainW740k18h18_18)))))

private theorem coverW740k18h18 : Covers false policyW740k18h18 18 18 :=
  ChainAt.cons partW740k18h18_0 (ChainAt.cons partW740k18h18_1 (ChainAt.cons partW740k18h18_2 (ChainAt.cons partW740k18h18_3 (ChainAt.cons partW740k18h18_4 (ChainAt.cons partW740k18h18_5 (ChainAt.cons partW740k18h18_6 (ChainAt.cons partW740k18h18_7 (ChainAt.cons partW740k18h18_8 (ChainAt.cons partW740k18h18_9 (ChainAt.cons partW740k18h18_10 (ChainAt.cons partW740k18h18_11 (ChainAt.cons partW740k18h18_12 (chainW740k18h18_13)))))))))))))

theorem rangeW740k18h18 : Section false 740 747 18 18 :=
  section_of (p:=8524) (u:=97516) (P:=39611) coverW740k18h18 tollW740k18h18 gainW740k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
