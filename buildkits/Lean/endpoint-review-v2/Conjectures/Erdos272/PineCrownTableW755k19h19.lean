module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 755 to 762, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW755k19h19 : Mid.Policy := ⟨755, 762, 8, 5, 8784, 97842, false⟩

private theorem gainW755k19h19 : WorstPoint.Gram.checkGain false 19 41297 755 8 = true := by
  decide +kernel

private theorem tollW755k19h19 : WorstPoint.hitToll policyW755k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW755k19h19_0 : entry false policyW755k19h19 19 19 254000 137157 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_1 : entry false policyW755k19h19 19 19 137157 117178 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_2 : entry false policyW755k19h19 19 19 117178 101317 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_3 : entry false policyW755k19h19 19 19 101317 91556 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_4 : entry false policyW755k19h19 19 19 91556 85511 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_5 : entry false policyW755k19h19 19 19 85511 82064 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_6 : entry false policyW755k19h19 19 19 82064 78057 5 1275361 0 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_7 : entry false policyW755k19h19 19 19 78057 75222 5 1174283 0 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_8 : entry false policyW755k19h19 19 19 75222 73061 5 1131701 0 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_9 : entry false policyW755k19h19 19 19 73061 71713 5 1104571 0 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_10 : entry false policyW755k19h19 19 19 71713 70746 5 1089185 0 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_11 : entry false policyW755k19h19 19 19 70746 69915 5 1078727 0 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_12 : entry false policyW755k19h19 19 19 69915 69361 5 1070077 0 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_13 : entry false policyW755k19h19 19 19 69361 68971 5 1064465 0 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_14 : entry false policyW755k19h19 19 19 68971 68710 5 1060585 0 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_16 : entry false policyW755k19h19 19 19 68710 64696 5 1058019 0 74219 = true := by
  decide +kernel

private theorem partW755k19h19_17 : entry false policyW755k19h19 19 19 64696 62413 5 1021223 0 74219 = true := by
  decide +kernel

private theorem partW755k19h19_18 : entry false policyW755k19h19 19 19 62413 60984 5 1002131 0 74219 = true := by
  decide +kernel

private theorem partW755k19h19_19 : entry false policyW755k19h19 19 19 60984 60171 5 990599 0 74219 = true := by
  decide +kernel

private theorem partW755k19h19_20 : entry false policyW755k19h19 19 19 60171 59722 5 983993 0 74219 = true := by
  decide +kernel

private theorem partW755k19h19_21 : entry false policyW755k19h19 19 19 59722 59490 5 980325 0 74219 = true := by
  decide +kernel

private theorem partW755k19h19_23 : entry false policyW755k19h19 19 19 59490 57328 5 978425 0 37109 = true := by
  decide +kernel

private theorem partW755k19h19_24 : entry false policyW755k19h19 19 19 57328 56083 5 960533 0 37109 = true := by
  decide +kernel

private theorem partW755k19h19_25 : entry false policyW755k19h19 19 19 56083 55445 5 950075 0 37109 = true := by
  decide +kernel

private theorem partW755k19h19_26 : entry false policyW755k19h19 19 19 55445 55028 5 944673 0 37109 = true := by
  decide +kernel

private theorem partW755k19h19_27 : entry false policyW755k19h19 19 19 55028 54651 5 941122 0 37109 = true := by
  decide +kernel

private theorem partW755k19h19_28 : entry false policyW755k19h19 19 19 54651 54000 5 937904 0 37109 = true := by
  decide +kernel

private theorem partW755k19h19_29 : entry false policyW755k19h19 19 19 54000 52880 5 932318 0 37109 = true := by
  decide +kernel

private theorem partW755k19h19_30 : entry false policyW755k19h19 19 19 52880 50976 5 922628 0 37109 = true := by
  decide +kernel

private theorem partW755k19h19_31 : entry false policyW755k19h19 19 19 50976 47797 5 905916 0 37109 = true := by
  decide +kernel

private theorem partW755k19h19_32 : entry false policyW755k19h19 19 19 47797 42311 5 877302 0 37109 = true := by
  decide +kernel

private theorem partW755k19h19_33 : entry false policyW755k19h19 19 19 42311 32505 4 825586 0 37109 = true := by
  decide +kernel

private theorem partW755k19h19_34 : entry false policyW755k19h19 19 19 32505 14072 4 723966 0 37109 = true := by
  decide +kernel

private theorem partW755k19h19_35 : entry false policyW755k19h19 19 19 14072 0 2 477302 0 37109 = true := by
  decide +kernel

private theorem chainW755k19h19_27 : ChainAt false policyW755k19h19 19 19 55028 0 37109 :=
  ChainAt.cons partW755k19h19_27 (ChainAt.cons partW755k19h19_28 (ChainAt.cons partW755k19h19_29 (ChainAt.cons partW755k19h19_30 (ChainAt.cons partW755k19h19_31 (ChainAt.cons partW755k19h19_32 (ChainAt.cons partW755k19h19_33 (ChainAt.cons partW755k19h19_34 (ChainAt.endAt partW755k19h19_35))))))))

private theorem partW755k19h19_36 : entry false policyW755k19h19 19 19 59490 58718 5 978425 37109 74219 = true := by
  decide +kernel

private theorem partW755k19h19_37 : entry false policyW755k19h19 19 19 58718 58194 5 972073 37109 74219 = true := by
  decide +kernel

private theorem partW755k19h19_38 : entry false policyW755k19h19 19 19 58194 57907 5 967739 37109 74219 = true := by
  decide +kernel

private theorem partW755k19h19_40 : entry false policyW755k19h19 19 19 57907 56560 5 965357 37109 55664 = true := by
  decide +kernel

private theorem partW755k19h19_41 : entry false policyW755k19h19 19 19 56560 55785 5 954095 37109 55664 = true := by
  decide +kernel

private theorem partW755k19h19_42 : entry false policyW755k19h19 19 19 55785 55347 5 947555 37109 55664 = true := by
  decide +kernel

private theorem partW755k19h19_43 : entry false policyW755k19h19 19 19 55347 55066 5 943839 37109 55664 = true := by
  decide +kernel

private theorem partW755k19h19_44 : entry false policyW755k19h19 19 19 55066 54817 5 941446 37109 55664 = true := by
  decide +kernel

private theorem partW755k19h19_45 : entry false policyW755k19h19 19 19 54817 54406 5 939322 37109 55664 = true := by
  decide +kernel

private theorem partW755k19h19_46 : entry false policyW755k19h19 19 19 54406 53712 5 935804 37109 55664 = true := by
  decide +kernel

private theorem partW755k19h19_47 : entry false policyW755k19h19 19 19 53712 52526 5 929834 37109 55664 = true := by
  decide +kernel

private theorem partW755k19h19_48 : entry false policyW755k19h19 19 19 52526 50515 5 919544 37109 55664 = true := by
  decide +kernel

private theorem partW755k19h19_49 : entry false policyW755k19h19 19 19 50515 47037 5 901822 37109 55664 = true := by
  decide +kernel

private theorem partW755k19h19_50 : entry false policyW755k19h19 19 19 47037 40970 5 870322 37109 55664 = true := by
  decide +kernel

private theorem partW755k19h19_51 : entry false policyW755k19h19 19 19 40970 30143 4 812442 37109 55664 = true := by
  decide +kernel

private theorem partW755k19h19_52 : entry false policyW755k19h19 19 19 30143 9056 4 697270 37109 55664 = true := by
  decide +kernel

private theorem chainW755k19h19_53 : ChainAt false policyW755k19h19 19 19 9056 37109 55664 :=
  ChainAt.close (by decide +kernel : min 55664 (Maple.exteriorCost 9056) < 37109)

private theorem chainW755k19h19_40 : ChainAt false policyW755k19h19 19 19 57907 37109 55664 :=
  ChainAt.cons partW755k19h19_40 (ChainAt.cons partW755k19h19_41 (ChainAt.cons partW755k19h19_42 (ChainAt.cons partW755k19h19_43 (ChainAt.cons partW755k19h19_44 (ChainAt.cons partW755k19h19_45 (ChainAt.cons partW755k19h19_46 (ChainAt.cons partW755k19h19_47 (ChainAt.cons partW755k19h19_48 (ChainAt.cons partW755k19h19_49 (ChainAt.cons partW755k19h19_50 (ChainAt.cons partW755k19h19_51 (ChainAt.cons partW755k19h19_52 (chainW755k19h19_53)))))))))))))

private theorem partW755k19h19_54 : entry false policyW755k19h19 19 19 57907 56947 5 965357 55664 74219 = true := by
  decide +kernel

private theorem partW755k19h19_55 : entry false policyW755k19h19 19 19 56947 56389 5 957345 55664 74219 = true := by
  decide +kernel

private theorem partW755k19h19_56 : entry false policyW755k19h19 19 19 56389 56056 5 952657 55664 74219 = true := by
  decide +kernel

private theorem partW755k19h19_58 : entry false policyW755k19h19 19 19 56056 55029 5 949847 55664 64941 = true := by
  decide +kernel

private theorem partW755k19h19_59 : entry false policyW755k19h19 19 19 55029 54339 5 941133 55664 64941 = true := by
  decide +kernel

private theorem partW755k19h19_60 : entry false policyW755k19h19 19 19 54339 53203 5 935230 55664 64941 = true := by
  decide +kernel

private theorem partW755k19h19_61 : entry false policyW755k19h19 19 19 53203 51236 5 925432 55664 64941 = true := by
  decide +kernel

private theorem partW755k19h19_62 : entry false policyW755k19h19 19 19 51236 47848 5 908216 55664 64941 = true := by
  decide +kernel

private theorem partW755k19h19_63 : entry false policyW755k19h19 19 19 47848 41829 5 877768 55664 64941 = true := by
  decide +kernel

private theorem partW755k19h19_64 : entry false policyW755k19h19 19 19 41829 30933 5 820886 55664 64941 = true := by
  decide +kernel

private theorem partW755k19h19_65 : entry false policyW755k19h19 19 19 30933 9302 5 706312 55664 64941 = true := by
  decide +kernel

private theorem chainW755k19h19_66 : ChainAt false policyW755k19h19 19 19 9302 55664 64941 :=
  ChainAt.close (by decide +kernel : min 64941 (Maple.exteriorCost 9302) < 55664)

private theorem partW755k19h19_67 : entry false policyW755k19h19 19 19 56056 55064 5 949847 64941 74219 = true := by
  decide +kernel

private theorem partW755k19h19_68 : entry false policyW755k19h19 19 19 55064 54378 5 941431 64941 74219 = true := by
  decide +kernel

private theorem partW755k19h19_69 : entry false policyW755k19h19 19 19 54378 53295 5 935564 64941 74219 = true := by
  decide +kernel

private theorem partW755k19h19_70 : entry false policyW755k19h19 19 19 53295 51403 5 926230 64941 74219 = true := by
  decide +kernel

private theorem partW755k19h19_71 : entry false policyW755k19h19 19 19 51403 48129 5 909690 64941 74219 = true := by
  decide +kernel

private theorem partW755k19h19_72 : entry false policyW755k19h19 19 19 48129 42323 5 880334 64941 74219 = true := by
  decide +kernel

private theorem partW755k19h19_73 : entry false policyW755k19h19 19 19 42323 31513 5 825704 64941 74219 = true := by
  decide +kernel

private theorem partW755k19h19_74 : entry false policyW755k19h19 19 19 31513 8941 5 712878 64941 74219 = true := by
  decide +kernel

private theorem chainW755k19h19_75 : ChainAt false policyW755k19h19 19 19 8941 64941 74219 :=
  ChainAt.close (by decide +kernel : min 74219 (Maple.exteriorCost 8941) < 64941)

private theorem chainW755k19h19_57 : ChainAt false policyW755k19h19 19 19 56056 55664 74219 :=
  ChainAt.split (mid:=64941) (ChainAt.cons partW755k19h19_58 (ChainAt.cons partW755k19h19_59 (ChainAt.cons partW755k19h19_60 (ChainAt.cons partW755k19h19_61 (ChainAt.cons partW755k19h19_62 (ChainAt.cons partW755k19h19_63 (ChainAt.cons partW755k19h19_64 (ChainAt.cons partW755k19h19_65 (chainW755k19h19_66))))))))) (ChainAt.cons partW755k19h19_67 (ChainAt.cons partW755k19h19_68 (ChainAt.cons partW755k19h19_69 (ChainAt.cons partW755k19h19_70 (ChainAt.cons partW755k19h19_71 (ChainAt.cons partW755k19h19_72 (ChainAt.cons partW755k19h19_73 (ChainAt.cons partW755k19h19_74 (chainW755k19h19_75)))))))))

private theorem chainW755k19h19_54 : ChainAt false policyW755k19h19 19 19 57907 55664 74219 :=
  ChainAt.cons partW755k19h19_54 (ChainAt.cons partW755k19h19_55 (ChainAt.cons partW755k19h19_56 (chainW755k19h19_57)))

private theorem chainW755k19h19_39 : ChainAt false policyW755k19h19 19 19 57907 37109 74219 :=
  ChainAt.split (mid:=55664) (chainW755k19h19_40) (chainW755k19h19_54)

private theorem chainW755k19h19_22 : ChainAt false policyW755k19h19 19 19 59490 0 74219 :=
  ChainAt.split (mid:=37109) (ChainAt.cons partW755k19h19_23 (ChainAt.cons partW755k19h19_24 (ChainAt.cons partW755k19h19_25 (ChainAt.cons partW755k19h19_26 (chainW755k19h19_27))))) (ChainAt.cons partW755k19h19_36 (ChainAt.cons partW755k19h19_37 (ChainAt.cons partW755k19h19_38 (chainW755k19h19_39))))

private theorem partW755k19h19_76 : entry false policyW755k19h19 19 19 68710 67239 5 1058019 74219 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_77 : entry false policyW755k19h19 19 19 67239 66133 5 1043985 74219 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_78 : entry false policyW755k19h19 19 19 66133 65343 5 1033871 74219 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_79 : entry false policyW755k19h19 19 19 65343 64698 5 1026853 74219 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_80 : entry false policyW755k19h19 19 19 64698 64177 5 1021241 74219 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_81 : entry false policyW755k19h19 19 19 64177 63807 5 1016781 74219 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_82 : entry false policyW755k19h19 19 19 63807 63542 5 1013653 74219 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_83 : entry false policyW755k19h19 19 19 63542 63105 5 1011429 74219 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_84 : entry false policyW755k19h19 19 19 63105 62818 5 1007799 74219 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_86 : entry false policyW755k19h19 19 19 62818 61006 5 1005435 74219 104464 = true := by
  decide +kernel

private theorem partW755k19h19_87 : entry false policyW755k19h19 19 19 61006 59858 5 990777 74219 104464 = true := by
  decide +kernel

private theorem partW755k19h19_88 : entry false policyW755k19h19 19 19 59858 59157 5 981437 74219 104464 = true := by
  decide +kernel

private theorem partW755k19h19_89 : entry false policyW755k19h19 19 19 59157 58689 5 975691 74219 104464 = true := by
  decide +kernel

private theorem partW755k19h19_90 : entry false policyW755k19h19 19 19 58689 58342 5 971835 74219 104464 = true := by
  decide +kernel

private theorem partW755k19h19_92 : entry false policyW755k19h19 19 19 58342 57084 5 968965 74219 89341 = true := by
  decide +kernel

private theorem partW755k19h19_93 : entry false policyW755k19h19 19 19 57084 56296 5 958493 74219 89341 = true := by
  decide +kernel

private theorem partW755k19h19_94 : entry false policyW755k19h19 19 19 56296 55795 5 951873 74219 89341 = true := by
  decide +kernel

private theorem partW755k19h19_95 : entry false policyW755k19h19 19 19 55795 55377 5 947641 74219 89341 = true := by
  decide +kernel

private theorem partW755k19h19_96 : entry false policyW755k19h19 19 19 55377 55050 5 944095 74219 89341 = true := by
  decide +kernel

private theorem partW755k19h19_98 : entry false policyW755k19h19 19 19 55050 54143 5 941311 74219 81780 = true := by
  decide +kernel

private theorem partW755k19h19_99 : entry false policyW755k19h19 19 19 54143 52703 5 933546 74219 81780 = true := by
  decide +kernel

private theorem partW755k19h19_100 : entry false policyW755k19h19 19 19 52703 50165 5 921086 74219 81780 = true := by
  decide +kernel

private theorem partW755k19h19_101 : entry false policyW755k19h19 19 19 50165 45625 5 898702 74219 81780 = true := by
  decide +kernel

private theorem partW755k19h19_102 : entry false policyW755k19h19 19 19 45625 37222 5 857202 74219 81780 = true := by
  decide +kernel

private theorem partW755k19h19_103 : entry false policyW755k19h19 19 19 37222 19863 5 774522 74219 81780 = true := by
  decide +kernel

private theorem chainW755k19h19_104 : ChainAt false policyW755k19h19 19 19 19863 74219 81780 :=
  ChainAt.close (by decide +kernel : min 81780 (Maple.exteriorCost 19863) < 74219)

private theorem chainW755k19h19_101 : ChainAt false policyW755k19h19 19 19 50165 74219 81780 :=
  ChainAt.cons partW755k19h19_101 (ChainAt.cons partW755k19h19_102 (ChainAt.cons partW755k19h19_103 (chainW755k19h19_104)))

private theorem partW755k19h19_105 : entry false policyW755k19h19 19 19 55050 53988 5 941311 81780 89341 = true := by
  decide +kernel

private theorem partW755k19h19_106 : entry false policyW755k19h19 19 19 53988 52306 5 932214 81780 89341 = true := by
  decide +kernel

private theorem partW755k19h19_107 : entry false policyW755k19h19 19 19 52306 49287 5 917622 81780 89341 = true := by
  decide +kernel

private theorem partW755k19h19_108 : entry false policyW755k19h19 19 19 49287 43682 5 890828 81780 89341 = true := by
  decide +kernel

private theorem partW755k19h19_109 : entry false policyW755k19h19 19 19 43682 32527 5 838810 81780 89341 = true := by
  decide +kernel

private theorem chainW755k19h19_110 : ChainAt false policyW755k19h19 19 19 32527 81780 89341 :=
  ChainAt.close (by decide +kernel : min 89341 (Maple.exteriorCost 32527) < 81780)

private theorem chainW755k19h19_108 : ChainAt false policyW755k19h19 19 19 49287 81780 89341 :=
  ChainAt.cons partW755k19h19_108 (ChainAt.cons partW755k19h19_109 (chainW755k19h19_110))

private theorem chainW755k19h19_97 : ChainAt false policyW755k19h19 19 19 55050 74219 89341 :=
  ChainAt.split (mid:=81780) (ChainAt.cons partW755k19h19_98 (ChainAt.cons partW755k19h19_99 (ChainAt.cons partW755k19h19_100 (chainW755k19h19_101)))) (ChainAt.cons partW755k19h19_105 (ChainAt.cons partW755k19h19_106 (ChainAt.cons partW755k19h19_107 (chainW755k19h19_108))))

private theorem partW755k19h19_111 : entry false policyW755k19h19 19 19 58342 56867 5 968965 89341 104464 = true := by
  decide +kernel

private theorem partW755k19h19_112 : entry false policyW755k19h19 19 19 56867 55872 5 956675 89341 104464 = true := by
  decide +kernel

private theorem partW755k19h19_113 : entry false policyW755k19h19 19 19 55872 54997 5 948293 89341 104464 = true := by
  decide +kernel

private theorem partW755k19h19_114 : entry false policyW755k19h19 19 19 54997 54319 5 940859 89341 104464 = true := by
  decide +kernel

private theorem partW755k19h19_115 : entry false policyW755k19h19 19 19 54319 53179 5 935058 89341 104464 = true := by
  decide +kernel

private theorem partW755k19h19_116 : entry false policyW755k19h19 19 19 53179 51091 5 925224 89341 104464 = true := by
  decide +kernel

private theorem partW755k19h19_117 : entry false policyW755k19h19 19 19 51091 47230 5 906934 89341 104464 = true := by
  decide +kernel

private theorem partW755k19h19_118 : entry false policyW755k19h19 19 19 47230 39126 5 872100 89341 104464 = true := by
  decide +kernel

private theorem chainW755k19h19_119 : ChainAt false policyW755k19h19 19 19 39126 89341 104464 :=
  ChainAt.close (by decide +kernel : min 104464 (Maple.exteriorCost 39126) < 89341)

private theorem chainW755k19h19_91 : ChainAt false policyW755k19h19 19 19 58342 74219 104464 :=
  ChainAt.split (mid:=89341) (ChainAt.cons partW755k19h19_92 (ChainAt.cons partW755k19h19_93 (ChainAt.cons partW755k19h19_94 (ChainAt.cons partW755k19h19_95 (ChainAt.cons partW755k19h19_96 (chainW755k19h19_97)))))) (ChainAt.cons partW755k19h19_111 (ChainAt.cons partW755k19h19_112 (ChainAt.cons partW755k19h19_113 (ChainAt.cons partW755k19h19_114 (ChainAt.cons partW755k19h19_115 (ChainAt.cons partW755k19h19_116 (ChainAt.cons partW755k19h19_117 (ChainAt.cons partW755k19h19_118 (chainW755k19h19_119)))))))))

private theorem chainW755k19h19_87 : ChainAt false policyW755k19h19 19 19 61006 74219 104464 :=
  ChainAt.cons partW755k19h19_87 (ChainAt.cons partW755k19h19_88 (ChainAt.cons partW755k19h19_89 (ChainAt.cons partW755k19h19_90 (chainW755k19h19_91))))

private theorem partW755k19h19_120 : entry false policyW755k19h19 19 19 62818 60542 5 1005435 104464 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_121 : entry false policyW755k19h19 19 19 60542 58606 5 987013 104464 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_122 : entry false policyW755k19h19 19 19 58606 56767 5 971149 104464 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_123 : entry false policyW755k19h19 19 19 56767 54969 5 955835 104464 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_124 : entry false policyW755k19h19 19 19 54969 52817 5 940621 104464 1000000 = true := by
  decide +kernel

private theorem partW755k19h19_125 : entry false policyW755k19h19 19 19 52817 48587 5 922078 104464 1000000 = true := by
  decide +kernel

private theorem chainW755k19h19_126 : ChainAt false policyW755k19h19 19 19 48587 104464 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 48587) < 104464)

private theorem chainW755k19h19_121 : ChainAt false policyW755k19h19 19 19 60542 104464 1000000 :=
  ChainAt.cons partW755k19h19_121 (ChainAt.cons partW755k19h19_122 (ChainAt.cons partW755k19h19_123 (ChainAt.cons partW755k19h19_124 (ChainAt.cons partW755k19h19_125 (chainW755k19h19_126)))))

private theorem chainW755k19h19_85 : ChainAt false policyW755k19h19 19 19 62818 74219 1000000 :=
  ChainAt.split (mid:=104464) (ChainAt.cons partW755k19h19_86 (chainW755k19h19_87)) (ChainAt.cons partW755k19h19_120 (chainW755k19h19_121))

private theorem chainW755k19h19_15 : ChainAt false policyW755k19h19 19 19 68710 0 1000000 :=
  ChainAt.split (mid:=74219) (ChainAt.cons partW755k19h19_16 (ChainAt.cons partW755k19h19_17 (ChainAt.cons partW755k19h19_18 (ChainAt.cons partW755k19h19_19 (ChainAt.cons partW755k19h19_20 (ChainAt.cons partW755k19h19_21 (chainW755k19h19_22))))))) (ChainAt.cons partW755k19h19_76 (ChainAt.cons partW755k19h19_77 (ChainAt.cons partW755k19h19_78 (ChainAt.cons partW755k19h19_79 (ChainAt.cons partW755k19h19_80 (ChainAt.cons partW755k19h19_81 (ChainAt.cons partW755k19h19_82 (ChainAt.cons partW755k19h19_83 (ChainAt.cons partW755k19h19_84 (chainW755k19h19_85))))))))))

private theorem chainW755k19h19_13 : ChainAt false policyW755k19h19 19 19 69361 0 1000000 :=
  ChainAt.cons partW755k19h19_13 (ChainAt.cons partW755k19h19_14 (chainW755k19h19_15))

private theorem coverW755k19h19 : Covers false policyW755k19h19 19 19 :=
  ChainAt.cons partW755k19h19_0 (ChainAt.cons partW755k19h19_1 (ChainAt.cons partW755k19h19_2 (ChainAt.cons partW755k19h19_3 (ChainAt.cons partW755k19h19_4 (ChainAt.cons partW755k19h19_5 (ChainAt.cons partW755k19h19_6 (ChainAt.cons partW755k19h19_7 (ChainAt.cons partW755k19h19_8 (ChainAt.cons partW755k19h19_9 (ChainAt.cons partW755k19h19_10 (ChainAt.cons partW755k19h19_11 (ChainAt.cons partW755k19h19_12 (chainW755k19h19_13)))))))))))))

theorem rangeW755k19h19 : Section false 755 762 19 19 :=
  section_of (p:=8784) (u:=97842) (P:=41297) coverW755k19h19 tollW755k19h19 gainW755k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
