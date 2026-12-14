module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 690 to 693, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL690k18h18 : Mid.Policy := ⟨690, 693, 8, 5, 9117, 101179, false⟩

private theorem gainL690k18h18 : WorstPoint.Gram.checkGain true 17 43527 690 4 = true := by
  decide +kernel

private theorem tollL690k18h18 : WorstPoint.hitToll policyL690k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL690k18h18_0 : entry false policyL690k18h18 18 18 254000 140413 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_1 : entry false policyL690k18h18 18 18 140413 119508 4 1502071 0 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_2 : entry false policyL690k18h18 18 18 119508 104237 4 1385999 0 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_3 : entry false policyL690k18h18 18 18 104237 94001 4 1294633 0 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_4 : entry false policyL690k18h18 18 18 94001 88004 4 1229585 0 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_5 : entry false policyL690k18h18 18 18 88004 84516 4 1189821 0 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_6 : entry false policyL690k18h18 18 18 84516 82423 4 1166067 0 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_7 : entry false policyL690k18h18 18 18 82423 80837 4 1151579 0 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_8 : entry false policyL690k18h18 18 18 80837 80029 4 1140475 0 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_9 : entry false policyL690k18h18 18 18 80029 79592 4 1134777 0 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_10 : entry false policyL690k18h18 18 18 79592 79151 5 1131685 0 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_11 : entry false policyL690k18h18 18 18 79151 78882 5 1128553 0 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_13 : entry false policyL690k18h18 18 18 78882 73945 5 1126639 0 86336 = true := by
  decide +kernel

private theorem partL690k18h18_14 : entry false policyL690k18h18 18 18 73945 71058 5 1090915 0 86336 = true := by
  decide +kernel

private theorem partL690k18h18_15 : entry false policyL690k18h18 18 18 71058 69235 5 1069471 0 86336 = true := by
  decide +kernel

private theorem partL690k18h18_16 : entry false policyL690k18h18 18 18 69235 68130 5 1055703 0 86336 = true := by
  decide +kernel

private theorem partL690k18h18_17 : entry false policyL690k18h18 18 18 68130 67562 5 1047271 0 86336 = true := by
  decide +kernel

private theorem partL690k18h18_18 : entry false policyL690k18h18 18 18 67562 67262 5 1042909 0 86336 = true := by
  decide +kernel

private theorem partL690k18h18_20 : entry false policyL690k18h18 18 18 67262 64480 5 1040599 0 43168 = true := by
  decide +kernel

private theorem partL690k18h18_21 : entry false policyL690k18h18 18 18 64480 62660 5 1018919 0 43168 = true := by
  decide +kernel

private theorem partL690k18h18_22 : entry false policyL690k18h18 18 18 62660 61578 5 1004481 0 43168 = true := by
  decide +kernel

private theorem partL690k18h18_23 : entry false policyL690k18h18 18 18 61578 60966 5 995799 0 43168 = true := by
  decide +kernel

private theorem partL690k18h18_24 : entry false policyL690k18h18 18 18 60966 60562 5 990853 0 43168 = true := by
  decide +kernel

private theorem partL690k18h18_25 : entry false policyL690k18h18 18 18 60562 60295 5 987575 0 43168 = true := by
  decide +kernel

private theorem partL690k18h18_27 : entry false policyL690k18h18 18 18 60295 58612 5 985403 0 21584 = true := by
  decide +kernel

private theorem partL690k18h18_28 : entry false policyL690k18h18 18 18 58612 55959 4 971598 0 21584 = true := by
  decide +kernel

private theorem partL690k18h18_29 : entry false policyL690k18h18 18 18 55959 51217 4 949428 0 21584 = true := by
  decide +kernel

private theorem partL690k18h18_30 : entry false policyL690k18h18 18 18 51217 42599 4 908448 0 21584 = true := by
  decide +kernel

private theorem partL690k18h18_31 : entry false policyL690k18h18 18 18 42599 26645 4 828782 0 21584 = true := by
  decide +kernel

private theorem partL690k18h18_32 : entry false policyL690k18h18 18 18 26645 0 3 656132 0 21584 = true := by
  decide +kernel

private theorem chainL690k18h18_27 : ChainAt false policyL690k18h18 18 18 60295 0 21584 :=
  ChainAt.cons partL690k18h18_27 (ChainAt.cons partL690k18h18_28 (ChainAt.cons partL690k18h18_29 (ChainAt.cons partL690k18h18_30 (ChainAt.cons partL690k18h18_31 (ChainAt.endAt partL690k18h18_32)))))

private theorem partL690k18h18_33 : entry false policyL690k18h18 18 18 60295 59178 4 985402 21584 43168 = true := by
  decide +kernel

private theorem partL690k18h18_34 : entry false policyL690k18h18 18 18 59178 57205 4 976262 21584 43168 = true := by
  decide +kernel

private theorem partL690k18h18_35 : entry false policyL690k18h18 18 18 57205 53686 4 959904 21584 43168 = true := by
  decide +kernel

private theorem partL690k18h18_36 : entry false policyL690k18h18 18 18 53686 47374 4 930010 21584 43168 = true := by
  decide +kernel

private theorem partL690k18h18_37 : entry false policyL690k18h18 18 18 47374 35955 4 873824 21584 43168 = true := by
  decide +kernel

private theorem partL690k18h18_38 : entry false policyL690k18h18 18 18 35955 14501 4 761674 21584 43168 = true := by
  decide +kernel

private theorem partL690k18h18_39 : entry false policyL690k18h18 18 18 14501 0 2 484882 21584 43168 = true := by
  decide +kernel

private theorem chainL690k18h18_33 : ChainAt false policyL690k18h18 18 18 60295 21584 43168 :=
  ChainAt.cons partL690k18h18_33 (ChainAt.cons partL690k18h18_34 (ChainAt.cons partL690k18h18_35 (ChainAt.cons partL690k18h18_36 (ChainAt.cons partL690k18h18_37 (ChainAt.cons partL690k18h18_38 (ChainAt.endAt partL690k18h18_39))))))

private theorem chainL690k18h18_26 : ChainAt false policyL690k18h18 18 18 60295 0 43168 :=
  ChainAt.split (mid:=21584) (chainL690k18h18_27) (chainL690k18h18_33)

private theorem partL690k18h18_40 : entry false policyL690k18h18 18 18 67262 66368 5 1040599 43168 86336 = true := by
  decide +kernel

private theorem partL690k18h18_41 : entry false policyL690k18h18 18 18 66368 65833 5 1033681 43168 86336 = true := by
  decide +kernel

private theorem partL690k18h18_42 : entry false policyL690k18h18 18 18 65833 65249 5 1029519 43168 86336 = true := by
  decide +kernel

private theorem partL690k18h18_43 : entry false policyL690k18h18 18 18 65249 64870 5 1024957 43168 86336 = true := by
  decide +kernel

private theorem partL690k18h18_44 : entry false policyL690k18h18 18 18 64870 64633 5 1021985 43168 86336 = true := by
  decide +kernel

private theorem partL690k18h18_46 : entry false policyL690k18h18 18 18 64633 63111 5 1020123 43168 64752 = true := by
  decide +kernel

private theorem partL690k18h18_47 : entry false policyL690k18h18 18 18 63111 62133 5 1008079 43168 64752 = true := by
  decide +kernel

private theorem partL690k18h18_48 : entry false policyL690k18h18 18 18 62133 61476 5 1000261 43168 64752 = true := by
  decide +kernel

private theorem partL690k18h18_49 : entry false policyL690k18h18 18 18 61476 61070 5 994977 43168 64752 = true := by
  decide +kernel

private theorem partL690k18h18_50 : entry false policyL690k18h18 18 18 61070 60631 4 991694 43168 64752 = true := by
  decide +kernel

private theorem partL690k18h18_51 : entry false policyL690k18h18 18 18 60631 59856 4 988136 43168 64752 = true := by
  decide +kernel

private theorem partL690k18h18_52 : entry false policyL690k18h18 18 18 59856 58486 4 981820 43168 64752 = true := by
  decide +kernel

private theorem partL690k18h18_53 : entry false policyL690k18h18 18 18 58486 56057 4 970556 43168 64752 = true := by
  decide +kernel

private theorem partL690k18h18_54 : entry false policyL690k18h18 18 18 56057 51757 4 950256 43168 64752 = true := by
  decide +kernel

private theorem partL690k18h18_55 : entry false policyL690k18h18 18 18 51757 43997 4 913208 43168 64752 = true := by
  decide +kernel

private theorem partL690k18h18_56 : entry false policyL690k18h18 18 18 43997 29813 4 842220 43168 64752 = true := by
  decide +kernel

private theorem partL690k18h18_57 : entry false policyL690k18h18 18 18 29813 2068 4 693858 43168 64752 = true := by
  decide +kernel

private theorem chainL690k18h18_58 : ChainAt false policyL690k18h18 18 18 2068 43168 64752 :=
  ChainAt.close (by decide +kernel : min 64752 (Maple.exteriorCost 2068) < 43168)

private theorem chainL690k18h18_47 : ChainAt false policyL690k18h18 18 18 63111 43168 64752 :=
  ChainAt.cons partL690k18h18_47 (ChainAt.cons partL690k18h18_48 (ChainAt.cons partL690k18h18_49 (ChainAt.cons partL690k18h18_50 (ChainAt.cons partL690k18h18_51 (ChainAt.cons partL690k18h18_52 (ChainAt.cons partL690k18h18_53 (ChainAt.cons partL690k18h18_54 (ChainAt.cons partL690k18h18_55 (ChainAt.cons partL690k18h18_56 (ChainAt.cons partL690k18h18_57 (chainL690k18h18_58)))))))))))

private theorem partL690k18h18_59 : entry false policyL690k18h18 18 18 64633 63658 5 1020123 64752 86336 = true := by
  decide +kernel

private theorem partL690k18h18_60 : entry false policyL690k18h18 18 18 63658 62979 5 1012423 64752 86336 = true := by
  decide +kernel

private theorem partL690k18h18_61 : entry false policyL690k18h18 18 18 62979 62545 5 1007027 64752 86336 = true := by
  decide +kernel

private theorem partL690k18h18_62 : entry false policyL690k18h18 18 18 62545 62251 5 1003561 64752 86336 = true := by
  decide +kernel

private theorem partL690k18h18_64 : entry false policyL690k18h18 18 18 62251 60971 5 1001209 64752 75544 = true := by
  decide +kernel

private theorem partL690k18h18_65 : entry false policyL690k18h18 18 18 60971 59613 4 990894 64752 75544 = true := by
  decide +kernel

private theorem partL690k18h18_66 : entry false policyL690k18h18 18 18 59613 57228 4 979832 64752 75544 = true := by
  decide +kernel

private theorem partL690k18h18_67 : entry false policyL690k18h18 18 18 57228 52971 4 960096 64752 75544 = true := by
  decide +kernel

private theorem partL690k18h18_68 : entry false policyL690k18h18 18 18 52971 45360 4 923818 64752 75544 = true := by
  decide +kernel

private theorem partL690k18h18_69 : entry false policyL690k18h18 18 18 45360 31436 4 855116 64752 75544 = true := by
  decide +kernel

private theorem partL690k18h18_70 : entry false policyL690k18h18 18 18 31436 3293 4 712410 64752 75544 = true := by
  decide +kernel

private theorem chainL690k18h18_71 : ChainAt false policyL690k18h18 18 18 3293 64752 75544 :=
  ChainAt.close (by decide +kernel : min 75544 (Maple.exteriorCost 3293) < 64752)

private theorem partL690k18h18_72 : entry false policyL690k18h18 18 18 62251 61085 5 1001209 75544 86336 = true := by
  decide +kernel

private theorem partL690k18h18_73 : entry false policyL690k18h18 18 18 61085 59665 4 991816 75544 86336 = true := by
  decide +kernel

private theorem partL690k18h18_74 : entry false policyL690k18h18 18 18 59665 57147 4 980258 75544 86336 = true := by
  decide +kernel

private theorem partL690k18h18_75 : entry false policyL690k18h18 18 18 57147 52644 4 959418 75544 86336 = true := by
  decide +kernel

private theorem partL690k18h18_76 : entry false policyL690k18h18 18 18 52644 44539 4 920972 75544 86336 = true := by
  decide +kernel

private theorem partL690k18h18_77 : entry false policyL690k18h18 18 18 44539 29320 4 847372 75544 86336 = true := by
  decide +kernel

private theorem chainL690k18h18_78 : ChainAt false policyL690k18h18 18 18 29320 75544 86336 :=
  ChainAt.close (by decide +kernel : min 86336 (Maple.exteriorCost 29320) < 75544)

private theorem chainL690k18h18_63 : ChainAt false policyL690k18h18 18 18 62251 64752 86336 :=
  ChainAt.split (mid:=75544) (ChainAt.cons partL690k18h18_64 (ChainAt.cons partL690k18h18_65 (ChainAt.cons partL690k18h18_66 (ChainAt.cons partL690k18h18_67 (ChainAt.cons partL690k18h18_68 (ChainAt.cons partL690k18h18_69 (ChainAt.cons partL690k18h18_70 (chainL690k18h18_71)))))))) (ChainAt.cons partL690k18h18_72 (ChainAt.cons partL690k18h18_73 (ChainAt.cons partL690k18h18_74 (ChainAt.cons partL690k18h18_75 (ChainAt.cons partL690k18h18_76 (ChainAt.cons partL690k18h18_77 (chainL690k18h18_78)))))))

private theorem chainL690k18h18_60 : ChainAt false policyL690k18h18 18 18 63658 64752 86336 :=
  ChainAt.cons partL690k18h18_60 (ChainAt.cons partL690k18h18_61 (ChainAt.cons partL690k18h18_62 (chainL690k18h18_63)))

private theorem chainL690k18h18_45 : ChainAt false policyL690k18h18 18 18 64633 43168 86336 :=
  ChainAt.split (mid:=64752) (ChainAt.cons partL690k18h18_46 (chainL690k18h18_47)) (ChainAt.cons partL690k18h18_59 (chainL690k18h18_60))

private theorem chainL690k18h18_19 : ChainAt false policyL690k18h18 18 18 67262 0 86336 :=
  ChainAt.split (mid:=43168) (ChainAt.cons partL690k18h18_20 (ChainAt.cons partL690k18h18_21 (ChainAt.cons partL690k18h18_22 (ChainAt.cons partL690k18h18_23 (ChainAt.cons partL690k18h18_24 (ChainAt.cons partL690k18h18_25 (chainL690k18h18_26))))))) (ChainAt.cons partL690k18h18_40 (ChainAt.cons partL690k18h18_41 (ChainAt.cons partL690k18h18_42 (ChainAt.cons partL690k18h18_43 (ChainAt.cons partL690k18h18_44 (chainL690k18h18_45))))))

private theorem chainL690k18h18_13 : ChainAt false policyL690k18h18 18 18 78882 0 86336 :=
  ChainAt.cons partL690k18h18_13 (ChainAt.cons partL690k18h18_14 (ChainAt.cons partL690k18h18_15 (ChainAt.cons partL690k18h18_16 (ChainAt.cons partL690k18h18_17 (ChainAt.cons partL690k18h18_18 (chainL690k18h18_19))))))

private theorem partL690k18h18_79 : entry false policyL690k18h18 18 18 78882 77290 5 1126639 86336 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_80 : entry false policyL690k18h18 18 18 77290 76189 5 1115245 86336 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_81 : entry false policyL690k18h18 18 18 76189 75403 5 1107297 86336 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_82 : entry false policyL690k18h18 18 18 75403 74839 5 1101587 86336 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_83 : entry false policyL690k18h18 18 18 74839 74436 5 1097471 86336 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_84 : entry false policyL690k18h18 18 18 74436 74149 5 1094521 86336 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_85 : entry false policyL690k18h18 18 18 74149 73680 5 1092415 86336 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_86 : entry false policyL690k18h18 18 18 73680 73350 5 1088965 86336 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_87 : entry false policyL690k18h18 18 18 73350 73095 5 1086531 86336 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_89 : entry false policyL690k18h18 18 18 73095 70901 5 1084645 86336 122567 = true := by
  decide +kernel

private theorem partL690k18h18_90 : entry false policyL690k18h18 18 18 70901 69323 5 1068291 86336 122567 = true := by
  decide +kernel

private theorem partL690k18h18_91 : entry false policyL690k18h18 18 18 69323 68160 5 1056373 86336 122567 = true := by
  decide +kernel

private theorem partL690k18h18_92 : entry false policyL690k18h18 18 18 68160 67499 5 1047501 86336 122567 = true := by
  decide +kernel

private theorem partL690k18h18_93 : entry false policyL690k18h18 18 18 67499 67049 5 1042425 86336 122567 = true := by
  decide +kernel

private theorem partL690k18h18_94 : entry false policyL690k18h18 18 18 67049 66776 5 1038955 86336 122567 = true := by
  decide +kernel

private theorem partL690k18h18_96 : entry false policyL690k18h18 18 18 66776 65138 5 1036845 86336 104451 = true := by
  decide +kernel

private theorem partL690k18h18_97 : entry false policyL690k18h18 18 18 65138 63918 5 1024087 86336 104451 = true := by
  decide +kernel

private theorem partL690k18h18_98 : entry false policyL690k18h18 18 18 63918 62984 5 1014483 86336 104451 = true := by
  decide +kernel

private theorem partL690k18h18_99 : entry false policyL690k18h18 18 18 62984 62373 5 1007067 86336 104451 = true := by
  decide +kernel

private theorem partL690k18h18_100 : entry false policyL690k18h18 18 18 62373 61915 5 1002185 86336 104451 = true := by
  decide +kernel

private theorem partL690k18h18_101 : entry false policyL690k18h18 18 18 61915 61411 4 998510 86336 104451 = true := by
  decide +kernel

private theorem partL690k18h18_102 : entry false policyL690k18h18 18 18 61411 60528 4 994450 86336 104451 = true := by
  decide +kernel

private theorem partL690k18h18_103 : entry false policyL690k18h18 18 18 60528 58924 4 987298 86336 104451 = true := by
  decide +kernel

private theorem partL690k18h18_104 : entry false policyL690k18h18 18 18 58924 56026 4 974172 86336 104451 = true := by
  decide +kernel

private theorem partL690k18h18_105 : entry false policyL690k18h18 18 18 56026 50846 4 949994 86336 104451 = true := by
  decide +kernel

private theorem partL690k18h18_106 : entry false policyL690k18h18 18 18 50846 41212 4 905164 86336 104451 = true := by
  decide +kernel

private theorem chainL690k18h18_107 : ChainAt false policyL690k18h18 18 18 41212 86336 104451 :=
  ChainAt.close (by decide +kernel : min 104451 (Maple.exteriorCost 41212) < 86336)

private theorem partL690k18h18_108 : entry false policyL690k18h18 18 18 66776 65109 5 1036845 104451 122567 = true := by
  decide +kernel

private theorem partL690k18h18_109 : entry false policyL690k18h18 18 18 65109 63584 5 1023861 104451 122567 = true := by
  decide +kernel

private theorem partL690k18h18_110 : entry false policyL690k18h18 18 18 63584 62319 5 1011837 104451 122567 = true := by
  decide +kernel

private theorem partL690k18h18_111 : entry false policyL690k18h18 18 18 62319 61328 5 1001753 104451 122567 = true := by
  decide +kernel

private theorem partL690k18h18_112 : entry false policyL690k18h18 18 18 61328 59658 4 993780 104451 122567 = true := by
  decide +kernel

private theorem partL690k18h18_113 : entry false policyL690k18h18 18 18 59658 56563 4 980200 104451 122567 = true := by
  decide +kernel

private theorem partL690k18h18_114 : entry false policyL690k18h18 18 18 56563 50622 4 954520 104451 122567 = true := by
  decide +kernel

private theorem partL690k18h18_115 : entry false policyL690k18h18 18 18 50622 37623 4 903174 104451 122567 = true := by
  decide +kernel

private theorem chainL690k18h18_116 : ChainAt false policyL690k18h18 18 18 37623 104451 122567 :=
  ChainAt.close (by decide +kernel : min 122567 (Maple.exteriorCost 37623) < 104451)

private theorem chainL690k18h18_95 : ChainAt false policyL690k18h18 18 18 66776 86336 122567 :=
  ChainAt.split (mid:=104451) (ChainAt.cons partL690k18h18_96 (ChainAt.cons partL690k18h18_97 (ChainAt.cons partL690k18h18_98 (ChainAt.cons partL690k18h18_99 (ChainAt.cons partL690k18h18_100 (ChainAt.cons partL690k18h18_101 (ChainAt.cons partL690k18h18_102 (ChainAt.cons partL690k18h18_103 (ChainAt.cons partL690k18h18_104 (ChainAt.cons partL690k18h18_105 (ChainAt.cons partL690k18h18_106 (chainL690k18h18_107)))))))))))) (ChainAt.cons partL690k18h18_108 (ChainAt.cons partL690k18h18_109 (ChainAt.cons partL690k18h18_110 (ChainAt.cons partL690k18h18_111 (ChainAt.cons partL690k18h18_112 (ChainAt.cons partL690k18h18_113 (ChainAt.cons partL690k18h18_114 (ChainAt.cons partL690k18h18_115 (chainL690k18h18_116)))))))))

private theorem chainL690k18h18_93 : ChainAt false policyL690k18h18 18 18 67499 86336 122567 :=
  ChainAt.cons partL690k18h18_93 (ChainAt.cons partL690k18h18_94 (chainL690k18h18_95))

private theorem partL690k18h18_117 : entry false policyL690k18h18 18 18 73095 70828 5 1084645 122567 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_118 : entry false policyL690k18h18 18 18 70828 68629 5 1067743 122567 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_119 : entry false policyL690k18h18 18 18 68629 66312 5 1051087 122567 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_120 : entry false policyL690k18h18 18 18 66312 63752 5 1033247 122567 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_121 : entry false policyL690k18h18 18 18 63752 60722 5 1013169 122567 1000000 = true := by
  decide +kernel

private theorem partL690k18h18_122 : entry false policyL690k18h18 18 18 60722 56171 4 988874 122567 1000000 = true := by
  decide +kernel

private theorem chainL690k18h18_123 : ChainAt false policyL690k18h18 18 18 56171 122567 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 56171) < 122567)

private theorem chainL690k18h18_121 : ChainAt false policyL690k18h18 18 18 63752 122567 1000000 :=
  ChainAt.cons partL690k18h18_121 (ChainAt.cons partL690k18h18_122 (chainL690k18h18_123))

private theorem chainL690k18h18_88 : ChainAt false policyL690k18h18 18 18 73095 86336 1000000 :=
  ChainAt.split (mid:=122567) (ChainAt.cons partL690k18h18_89 (ChainAt.cons partL690k18h18_90 (ChainAt.cons partL690k18h18_91 (ChainAt.cons partL690k18h18_92 (chainL690k18h18_93))))) (ChainAt.cons partL690k18h18_117 (ChainAt.cons partL690k18h18_118 (ChainAt.cons partL690k18h18_119 (ChainAt.cons partL690k18h18_120 (chainL690k18h18_121)))))

private theorem chainL690k18h18_79 : ChainAt false policyL690k18h18 18 18 78882 86336 1000000 :=
  ChainAt.cons partL690k18h18_79 (ChainAt.cons partL690k18h18_80 (ChainAt.cons partL690k18h18_81 (ChainAt.cons partL690k18h18_82 (ChainAt.cons partL690k18h18_83 (ChainAt.cons partL690k18h18_84 (ChainAt.cons partL690k18h18_85 (ChainAt.cons partL690k18h18_86 (ChainAt.cons partL690k18h18_87 (chainL690k18h18_88)))))))))

private theorem chainL690k18h18_12 : ChainAt false policyL690k18h18 18 18 78882 0 1000000 :=
  ChainAt.split (mid:=86336) (chainL690k18h18_13) (chainL690k18h18_79)

private theorem coverL690k18h18 : Covers false policyL690k18h18 18 18 :=
  ChainAt.cons partL690k18h18_0 (ChainAt.cons partL690k18h18_1 (ChainAt.cons partL690k18h18_2 (ChainAt.cons partL690k18h18_3 (ChainAt.cons partL690k18h18_4 (ChainAt.cons partL690k18h18_5 (ChainAt.cons partL690k18h18_6 (ChainAt.cons partL690k18h18_7 (ChainAt.cons partL690k18h18_8 (ChainAt.cons partL690k18h18_9 (ChainAt.cons partL690k18h18_10 (ChainAt.cons partL690k18h18_11 (chainL690k18h18_12))))))))))))

theorem rangeL690k18h18 : Section 690 693 18 18 :=
  section_of (p:=9117) (u:=101179) (P:=43527) coverL690k18h18 tollL690k18h18 gainL690k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
