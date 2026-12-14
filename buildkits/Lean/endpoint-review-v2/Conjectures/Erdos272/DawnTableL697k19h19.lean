module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 697 to 702, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL697k19h19 : Mid.Policy := ⟨697, 702, 8, 5, 9487, 101975, false⟩

private theorem gainL697k19h19 : WorstPoint.Gram.checkGain true 18 46310 697 6 = true := by
  decide +kernel

private theorem tollL697k19h19 : WorstPoint.hitToll policyL697k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL697k19h19_0 : entry false policyL697k19h19 19 19 254000 144857 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_1 : entry false policyL697k19h19 19 19 144857 126649 4 1525605 0 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_2 : entry false policyL697k19h19 19 19 126649 118653 5 1426713 0 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_3 : entry false policyL697k19h19 19 19 118653 107733 5 1381043 0 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_4 : entry false policyL697k19h19 19 19 107733 100289 5 1316111 0 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_5 : entry false policyL697k19h19 19 19 100289 95426 5 1269939 0 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_6 : entry false policyL697k19h19 19 19 95426 92454 5 1238845 0 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_7 : entry false policyL697k19h19 19 19 92454 90708 5 1219451 0 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_8 : entry false policyL697k19h19 19 19 90708 89376 5 1207913 0 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_9 : entry false policyL697k19h19 19 19 89376 88445 5 1199035 0 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_10 : entry false policyL697k19h19 19 19 88445 87742 5 1192791 0 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_11 : entry false policyL697k19h19 19 19 87742 87371 5 1188053 0 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_12 : entry false policyL697k19h19 19 19 87371 87086 5 1185545 0 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_14 : entry false policyL697k19h19 19 19 87086 81961 5 1183615 0 96374 = true := by
  decide +kernel

private theorem partL697k19h19_15 : entry false policyL697k19h19 19 19 81961 79451 5 1148355 0 96374 = true := by
  decide +kernel

private theorem partL697k19h19_16 : entry false policyL697k19h19 19 19 79451 78138 5 1130685 0 96374 = true := by
  decide +kernel

private theorem partL697k19h19_17 : entry false policyL697k19h19 19 19 78138 77448 5 1121329 0 96374 = true := by
  decide +kernel

private theorem partL697k19h19_18 : entry false policyL697k19h19 19 19 77448 77128 5 1116381 0 96374 = true := by
  decide +kernel

private theorem partL697k19h19_20 : entry false policyL697k19h19 19 19 77128 74319 5 1114079 0 48187 = true := by
  decide +kernel

private theorem partL697k19h19_21 : entry false policyL697k19h19 19 19 74319 72724 5 1093663 0 48187 = true := by
  decide +kernel

private theorem partL697k19h19_22 : entry false policyL697k19h19 19 19 72724 70465 4 1081896 0 48187 = true := by
  decide +kernel

private theorem partL697k19h19_23 : entry false policyL697k19h19 19 19 70465 66725 4 1065010 0 48187 = true := by
  decide +kernel

private theorem partL697k19h19_24 : entry false policyL697k19h19 19 19 66725 60814 4 1036448 0 48187 = true := by
  decide +kernel

private theorem partL697k19h19_25 : entry false policyL697k19h19 19 19 60814 51316 4 989620 0 48187 = true := by
  decide +kernel

private theorem partL697k19h19_26 : entry false policyL697k19h19 19 19 51316 35826 4 909322 0 48187 = true := by
  decide +kernel

private theorem partL697k19h19_27 : entry false policyL697k19h19 19 19 35826 9798 4 760312 0 48187 = true := by
  decide +kernel

private theorem partL697k19h19_28 : entry false policyL697k19h19 19 19 9798 0 2 399140 0 48187 = true := by
  decide +kernel

private theorem chainL697k19h19_27 : ChainAt false policyL697k19h19 19 19 35826 0 48187 :=
  ChainAt.cons partL697k19h19_27 (ChainAt.endAt partL697k19h19_28)

private theorem partL697k19h19_29 : entry false policyL697k19h19 19 19 77128 76427 5 1114079 48187 96374 = true := by
  decide +kernel

private theorem partL697k19h19_30 : entry false policyL697k19h19 19 19 76427 76104 5 1109019 48187 96374 = true := by
  decide +kernel

private theorem partL697k19h19_31 : entry false policyL697k19h19 19 19 76104 75794 5 1106681 48187 96374 = true := by
  decide +kernel

private theorem partL697k19h19_33 : entry false policyL697k19h19 19 19 75794 74116 5 1104431 48187 72280 = true := by
  decide +kernel

private theorem partL697k19h19_34 : entry false policyL697k19h19 19 19 74116 73093 5 1092173 48187 72280 = true := by
  decide +kernel

private theorem partL697k19h19_35 : entry false policyL697k19h19 19 19 73093 71708 4 1084630 48187 72280 = true := by
  decide +kernel

private theorem partL697k19h19_36 : entry false policyL697k19h19 19 19 71708 69475 4 1074334 48187 72280 = true := by
  decide +kernel

private theorem partL697k19h19_37 : entry false policyL697k19h19 19 19 69475 65951 4 1057526 48187 72280 = true := by
  decide +kernel

private theorem partL697k19h19_38 : entry false policyL697k19h19 19 19 65951 60377 4 1030438 48187 72280 = true := by
  decide +kernel

private theorem partL697k19h19_39 : entry false policyL697k19h19 19 19 60377 51506 4 986070 48187 72280 = true := by
  decide +kernel

private theorem partL697k19h19_40 : entry false policyL697k19h19 19 19 51506 37210 4 910998 48187 72280 = true := by
  decide +kernel

private theorem partL697k19h19_41 : entry false policyL697k19h19 19 19 37210 13151 4 774796 48187 72280 = true := by
  decide +kernel

private theorem chainL697k19h19_42 : ChainAt false policyL697k19h19 19 19 13151 48187 72280 :=
  ChainAt.close (by decide +kernel : min 72280 (Maple.exteriorCost 13151) < 48187)

private theorem chainL697k19h19_36 : ChainAt false policyL697k19h19 19 19 71708 48187 72280 :=
  ChainAt.cons partL697k19h19_36 (ChainAt.cons partL697k19h19_37 (ChainAt.cons partL697k19h19_38 (ChainAt.cons partL697k19h19_39 (ChainAt.cons partL697k19h19_40 (ChainAt.cons partL697k19h19_41 (chainL697k19h19_42))))))

private theorem partL697k19h19_43 : entry false policyL697k19h19 19 19 75794 74978 5 1104431 72280 96374 = true := by
  decide +kernel

private theorem partL697k19h19_44 : entry false policyL697k19h19 19 19 74978 74415 5 1098487 72280 96374 = true := by
  decide +kernel

private theorem partL697k19h19_45 : entry false policyL697k19h19 19 19 74415 74070 5 1094367 72280 96374 = true := by
  decide +kernel

private theorem partL697k19h19_47 : entry false policyL697k19h19 19 19 74070 72752 5 1091835 72280 84327 = true := by
  decide +kernel

private theorem partL697k19h19_48 : entry false policyL697k19h19 19 19 72752 71177 4 1082104 72280 84327 = true := by
  decide +kernel

private theorem partL697k19h19_49 : entry false policyL697k19h19 19 19 71177 68649 4 1070362 72280 84327 = true := by
  decide +kernel

private theorem partL697k19h19_50 : entry false policyL697k19h19 19 19 68649 64632 4 1051240 72280 84327 = true := by
  decide +kernel

private theorem partL697k19h19_51 : entry false policyL697k19h19 19 19 64632 58300 4 1020114 72280 84327 = true := by
  decide +kernel

private theorem partL697k19h19_52 : entry false policyL697k19h19 19 19 58300 48102 4 969016 72280 84327 = true := by
  decide +kernel

private theorem partL697k19h19_53 : entry false policyL697k19h19 19 19 48102 31373 4 880488 72280 84327 = true := by
  decide +kernel

private theorem chainL697k19h19_54 : ChainAt false policyL697k19h19 19 19 31373 72280 84327 :=
  ChainAt.close (by decide +kernel : min 84327 (Maple.exteriorCost 31373) < 72280)

private theorem partL697k19h19_55 : entry false policyL697k19h19 19 19 74070 73026 5 1091835 84327 96374 = true := by
  decide +kernel

private theorem partL697k19h19_56 : entry false policyL697k19h19 19 19 73026 71929 4 1084134 84327 96374 = true := by
  decide +kernel

private theorem partL697k19h19_57 : entry false policyL697k19h19 19 19 71929 70215 4 1075984 84327 96374 = true := by
  decide +kernel

private theorem partL697k19h19_58 : entry false policyL697k19h19 19 19 70215 67485 4 1063126 84327 96374 = true := by
  decide +kernel

private theorem partL697k19h19_59 : entry false policyL697k19h19 19 19 67485 63178 4 1042316 84327 96374 = true := by
  decide +kernel

private theorem partL697k19h19_60 : entry false policyL697k19h19 19 19 63178 56298 4 1008610 84327 96374 = true := by
  decide +kernel

private theorem partL697k19h19_61 : entry false policyL697k19h19 19 19 56298 45233 4 952288 84327 96374 = true := by
  decide +kernel

private theorem partL697k19h19_62 : entry false policyL697k19h19 19 19 45233 26083 4 853924 84327 96374 = true := by
  decide +kernel

private theorem chainL697k19h19_63 : ChainAt false policyL697k19h19 19 19 26083 84327 96374 :=
  ChainAt.close (by decide +kernel : min 96374 (Maple.exteriorCost 26083) < 84327)

private theorem chainL697k19h19_46 : ChainAt false policyL697k19h19 19 19 74070 72280 96374 :=
  ChainAt.split (mid:=84327) (ChainAt.cons partL697k19h19_47 (ChainAt.cons partL697k19h19_48 (ChainAt.cons partL697k19h19_49 (ChainAt.cons partL697k19h19_50 (ChainAt.cons partL697k19h19_51 (ChainAt.cons partL697k19h19_52 (ChainAt.cons partL697k19h19_53 (chainL697k19h19_54)))))))) (ChainAt.cons partL697k19h19_55 (ChainAt.cons partL697k19h19_56 (ChainAt.cons partL697k19h19_57 (ChainAt.cons partL697k19h19_58 (ChainAt.cons partL697k19h19_59 (ChainAt.cons partL697k19h19_60 (ChainAt.cons partL697k19h19_61 (ChainAt.cons partL697k19h19_62 (chainL697k19h19_63)))))))))

private theorem chainL697k19h19_32 : ChainAt false policyL697k19h19 19 19 75794 48187 96374 :=
  ChainAt.split (mid:=72280) (ChainAt.cons partL697k19h19_33 (ChainAt.cons partL697k19h19_34 (ChainAt.cons partL697k19h19_35 (chainL697k19h19_36)))) (ChainAt.cons partL697k19h19_43 (ChainAt.cons partL697k19h19_44 (ChainAt.cons partL697k19h19_45 (chainL697k19h19_46))))

private theorem chainL697k19h19_19 : ChainAt false policyL697k19h19 19 19 77128 0 96374 :=
  ChainAt.split (mid:=48187) (ChainAt.cons partL697k19h19_20 (ChainAt.cons partL697k19h19_21 (ChainAt.cons partL697k19h19_22 (ChainAt.cons partL697k19h19_23 (ChainAt.cons partL697k19h19_24 (ChainAt.cons partL697k19h19_25 (ChainAt.cons partL697k19h19_26 (chainL697k19h19_27)))))))) (ChainAt.cons partL697k19h19_29 (ChainAt.cons partL697k19h19_30 (ChainAt.cons partL697k19h19_31 (chainL697k19h19_32))))

private theorem partL697k19h19_64 : entry false policyL697k19h19 19 19 87086 85791 5 1183615 96374 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_65 : entry false policyL697k19h19 19 19 85791 85029 5 1174807 96374 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_66 : entry false policyL697k19h19 19 19 85029 84554 5 1169591 96374 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_67 : entry false policyL697k19h19 19 19 84554 84273 5 1166329 96374 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_69 : entry false policyL697k19h19 19 19 84273 81767 5 1164395 96374 141091 = true := by
  decide +kernel

private theorem partL697k19h19_70 : entry false policyL697k19h19 19 19 81767 80286 5 1146999 96374 141091 = true := by
  decide +kernel

private theorem partL697k19h19_71 : entry false policyL697k19h19 19 19 80286 79383 5 1136593 96374 141091 = true := by
  decide +kernel

private theorem partL697k19h19_72 : entry false policyL697k19h19 19 19 79383 78927 5 1130201 96374 141091 = true := by
  decide +kernel

private theorem partL697k19h19_74 : entry false policyL697k19h19 19 19 78927 77243 5 1126959 96374 118732 = true := by
  decide +kernel

private theorem partL697k19h19_75 : entry false policyL697k19h19 19 19 77243 76334 5 1114907 96374 118732 = true := by
  decide +kernel

private theorem partL697k19h19_76 : entry false policyL697k19h19 19 19 76334 75750 5 1108347 96374 118732 = true := by
  decide +kernel

private theorem partL697k19h19_77 : entry false policyL697k19h19 19 19 75750 75413 5 1104111 96374 118732 = true := by
  decide +kernel

private theorem partL697k19h19_78 : entry false policyL697k19h19 19 19 75413 75185 5 1101659 96374 118732 = true := by
  decide +kernel

private theorem partL697k19h19_80 : entry false policyL697k19h19 19 19 75185 73861 5 1099997 96374 107553 = true := by
  decide +kernel

private theorem partL697k19h19_81 : entry false policyL697k19h19 19 19 73861 73035 5 1090297 96374 107553 = true := by
  decide +kernel

private theorem partL697k19h19_82 : entry false policyL697k19h19 19 19 73035 72176 4 1084200 96374 107553 = true := by
  decide +kernel

private theorem partL697k19h19_83 : entry false policyL697k19h19 19 19 72176 70827 4 1077824 96374 107553 = true := by
  decide +kernel

private theorem partL697k19h19_84 : entry false policyL697k19h19 19 19 70827 68642 4 1067734 96374 107553 = true := by
  decide +kernel

private theorem partL697k19h19_85 : entry false policyL697k19h19 19 19 68642 65193 4 1051186 96374 107553 = true := by
  decide +kernel

private theorem partL697k19h19_86 : entry false policyL697k19h19 19 19 65193 59708 4 1024518 96374 107553 = true := by
  decide +kernel

private theorem partL697k19h19_87 : entry false policyL697k19h19 19 19 59708 50852 4 980610 96374 107553 = true := by
  decide +kernel

private theorem partL697k19h19_88 : entry false policyL697k19h19 19 19 50852 35763 4 905216 96374 107553 = true := by
  decide +kernel

private theorem chainL697k19h19_89 : ChainAt false policyL697k19h19 19 19 35763 96374 107553 :=
  ChainAt.close (by decide +kernel : min 107553 (Maple.exteriorCost 35763) < 96374)

private theorem partL697k19h19_90 : entry false policyL697k19h19 19 19 75185 74024 5 1099997 107553 118732 = true := by
  decide +kernel

private theorem partL697k19h19_91 : entry false policyL697k19h19 19 19 74024 73239 5 1091497 107553 118732 = true := by
  decide +kernel

private theorem partL697k19h19_92 : entry false policyL697k19h19 19 19 73239 72690 5 1085711 107553 118732 = true := by
  decide +kernel

private theorem partL697k19h19_93 : entry false policyL697k19h19 19 19 72690 71837 4 1081644 107553 118732 = true := by
  decide +kernel

private theorem partL697k19h19_94 : entry false policyL697k19h19 19 19 71837 70455 4 1075298 107553 118732 = true := by
  decide +kernel

private theorem partL697k19h19_95 : entry false policyL697k19h19 19 19 70455 68247 4 1064936 107553 118732 = true := by
  decide +kernel

private theorem partL697k19h19_96 : entry false policyL697k19h19 19 19 68247 64726 4 1048166 107553 118732 = true := by
  decide +kernel

private theorem partL697k19h19_97 : entry false policyL697k19h19 19 19 64726 59038 4 1020854 107553 118732 = true := by
  decide +kernel

private theorem partL697k19h19_98 : entry false policyL697k19h19 19 19 59038 49638 4 975110 107553 118732 = true := by
  decide +kernel

private theorem chainL697k19h19_99 : ChainAt false policyL697k19h19 19 19 49638 107553 118732 :=
  ChainAt.close (by decide +kernel : min 118732 (Maple.exteriorCost 49638) < 107553)

private theorem chainL697k19h19_79 : ChainAt false policyL697k19h19 19 19 75185 96374 118732 :=
  ChainAt.split (mid:=107553) (ChainAt.cons partL697k19h19_80 (ChainAt.cons partL697k19h19_81 (ChainAt.cons partL697k19h19_82 (ChainAt.cons partL697k19h19_83 (ChainAt.cons partL697k19h19_84 (ChainAt.cons partL697k19h19_85 (ChainAt.cons partL697k19h19_86 (ChainAt.cons partL697k19h19_87 (ChainAt.cons partL697k19h19_88 (chainL697k19h19_89)))))))))) (ChainAt.cons partL697k19h19_90 (ChainAt.cons partL697k19h19_91 (ChainAt.cons partL697k19h19_92 (ChainAt.cons partL697k19h19_93 (ChainAt.cons partL697k19h19_94 (ChainAt.cons partL697k19h19_95 (ChainAt.cons partL697k19h19_96 (ChainAt.cons partL697k19h19_97 (ChainAt.cons partL697k19h19_98 (chainL697k19h19_99))))))))))

private theorem chainL697k19h19_77 : ChainAt false policyL697k19h19 19 19 75750 96374 118732 :=
  ChainAt.cons partL697k19h19_77 (ChainAt.cons partL697k19h19_78 (chainL697k19h19_79))

private theorem partL697k19h19_100 : entry false policyL697k19h19 19 19 78927 77614 5 1126959 118732 141091 = true := by
  decide +kernel

private theorem partL697k19h19_101 : entry false policyL697k19h19 19 19 77614 76778 5 1117573 118732 141091 = true := by
  decide +kernel

private theorem partL697k19h19_102 : entry false policyL697k19h19 19 19 76778 76283 5 1111555 118732 141091 = true := by
  decide +kernel

private theorem partL697k19h19_103 : entry false policyL697k19h19 19 19 76283 75856 5 1107977 118732 141091 = true := by
  decide +kernel

private theorem partL697k19h19_104 : entry false policyL697k19h19 19 19 75856 75591 5 1104881 118732 141091 = true := by
  decide +kernel

private theorem partL697k19h19_106 : entry false policyL697k19h19 19 19 75591 74406 5 1102955 118732 129911 = true := by
  decide +kernel

private theorem partL697k19h19_107 : entry false policyL697k19h19 19 19 74406 73522 5 1094301 118732 129911 = true := by
  decide +kernel

private theorem partL697k19h19_108 : entry false policyL697k19h19 19 19 73522 72910 5 1087799 118732 129911 = true := by
  decide +kernel

private theorem partL697k19h19_109 : entry false policyL697k19h19 19 19 72910 72319 4 1083276 118732 129911 = true := by
  decide +kernel

private theorem partL697k19h19_110 : entry false policyL697k19h19 19 19 72319 71363 4 1078888 118732 129911 = true := by
  decide +kernel

private theorem partL697k19h19_111 : entry false policyL697k19h19 19 19 71363 69818 4 1071756 118732 129911 = true := by
  decide +kernel

private theorem partL697k19h19_112 : entry false policyL697k19h19 19 19 69818 67285 4 1060124 118732 129911 = true := by
  decide +kernel

private theorem partL697k19h19_113 : entry false policyL697k19h19 19 19 67285 63216 4 1040776 118732 129911 = true := by
  decide +kernel

private theorem partL697k19h19_114 : entry false policyL697k19h19 19 19 63216 56369 4 1008912 118732 129911 = true := by
  decide +kernel

private theorem partL697k19h19_115 : entry false policyL697k19h19 19 19 56369 43089 4 952888 118732 129911 = true := by
  decide +kernel

private theorem chainL697k19h19_116 : ChainAt false policyL697k19h19 19 19 43089 118732 129911 :=
  ChainAt.close (by decide +kernel : min 129911 (Maple.exteriorCost 43089) < 118732)

private theorem partL697k19h19_117 : entry false policyL697k19h19 19 19 75591 74268 5 1102955 129911 141091 = true := by
  decide +kernel

private theorem partL697k19h19_118 : entry false policyL697k19h19 19 19 74268 73252 5 1093289 129911 141091 = true := by
  decide +kernel

private theorem partL697k19h19_119 : entry false policyL697k19h19 19 19 73252 72417 5 1085807 129911 141091 = true := by
  decide +kernel

private theorem partL697k19h19_120 : entry false policyL697k19h19 19 19 72417 71551 4 1079618 129911 141091 = true := by
  decide +kernel

private theorem partL697k19h19_121 : entry false policyL697k19h19 19 19 71551 70110 4 1073162 129911 141091 = true := by
  decide +kernel

private theorem partL697k19h19_122 : entry false policyL697k19h19 19 19 70110 67561 4 1062332 129911 141091 = true := by
  decide +kernel

private theorem partL697k19h19_123 : entry false policyL697k19h19 19 19 67561 63364 4 1042900 129911 141091 = true := by
  decide +kernel

private theorem partL697k19h19_124 : entry false policyL697k19h19 19 19 63364 55606 4 1010090 129911 141091 = true := by
  decide +kernel

private theorem chainL697k19h19_125 : ChainAt false policyL697k19h19 19 19 55606 129911 141091 :=
  ChainAt.close (by decide +kernel : min 141091 (Maple.exteriorCost 55606) < 129911)

private theorem chainL697k19h19_105 : ChainAt false policyL697k19h19 19 19 75591 118732 141091 :=
  ChainAt.split (mid:=129911) (ChainAt.cons partL697k19h19_106 (ChainAt.cons partL697k19h19_107 (ChainAt.cons partL697k19h19_108 (ChainAt.cons partL697k19h19_109 (ChainAt.cons partL697k19h19_110 (ChainAt.cons partL697k19h19_111 (ChainAt.cons partL697k19h19_112 (ChainAt.cons partL697k19h19_113 (ChainAt.cons partL697k19h19_114 (ChainAt.cons partL697k19h19_115 (chainL697k19h19_116))))))))))) (ChainAt.cons partL697k19h19_117 (ChainAt.cons partL697k19h19_118 (ChainAt.cons partL697k19h19_119 (ChainAt.cons partL697k19h19_120 (ChainAt.cons partL697k19h19_121 (ChainAt.cons partL697k19h19_122 (ChainAt.cons partL697k19h19_123 (ChainAt.cons partL697k19h19_124 (chainL697k19h19_125)))))))))

private theorem chainL697k19h19_103 : ChainAt false policyL697k19h19 19 19 76283 118732 141091 :=
  ChainAt.cons partL697k19h19_103 (ChainAt.cons partL697k19h19_104 (chainL697k19h19_105))

private theorem chainL697k19h19_73 : ChainAt false policyL697k19h19 19 19 78927 96374 141091 :=
  ChainAt.split (mid:=118732) (ChainAt.cons partL697k19h19_74 (ChainAt.cons partL697k19h19_75 (ChainAt.cons partL697k19h19_76 (chainL697k19h19_77)))) (ChainAt.cons partL697k19h19_100 (ChainAt.cons partL697k19h19_101 (ChainAt.cons partL697k19h19_102 (chainL697k19h19_103))))

private theorem partL697k19h19_126 : entry false policyL697k19h19 19 19 84273 82262 5 1164395 141091 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_127 : entry false policyL697k19h19 19 19 82262 80578 5 1150457 141091 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_128 : entry false policyL697k19h19 19 19 80578 79170 5 1138653 141091 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_129 : entry false policyL697k19h19 19 19 79170 78062 5 1128689 141091 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_130 : entry false policyL697k19h19 19 19 78062 77087 5 1120785 141091 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_131 : entry false policyL697k19h19 19 19 77087 76253 5 1113783 141091 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_132 : entry false policyL697k19h19 19 19 76253 75378 5 1107759 141091 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_133 : entry false policyL697k19h19 19 19 75378 74627 5 1101405 141091 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_134 : entry false policyL697k19h19 19 19 74627 73762 5 1095919 141091 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_135 : entry false policyL697k19h19 19 19 73762 72973 5 1089569 141091 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_136 : entry false policyL697k19h19 19 19 72973 71980 5 1083743 141091 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_137 : entry false policyL697k19h19 19 19 71980 70669 5 1076364 141091 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_138 : entry false policyL697k19h19 19 19 70669 68068 5 1066546 141091 1000000 = true := by
  decide +kernel

private theorem partL697k19h19_139 : entry false policyL697k19h19 19 19 68068 62792 5 1046794 141091 1000000 = true := by
  decide +kernel

private theorem chainL697k19h19_140 : ChainAt false policyL697k19h19 19 19 62792 141091 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 62792) < 141091)

private theorem chainL697k19h19_134 : ChainAt false policyL697k19h19 19 19 74627 141091 1000000 :=
  ChainAt.cons partL697k19h19_134 (ChainAt.cons partL697k19h19_135 (ChainAt.cons partL697k19h19_136 (ChainAt.cons partL697k19h19_137 (ChainAt.cons partL697k19h19_138 (ChainAt.cons partL697k19h19_139 (chainL697k19h19_140))))))

private theorem chainL697k19h19_68 : ChainAt false policyL697k19h19 19 19 84273 96374 1000000 :=
  ChainAt.split (mid:=141091) (ChainAt.cons partL697k19h19_69 (ChainAt.cons partL697k19h19_70 (ChainAt.cons partL697k19h19_71 (ChainAt.cons partL697k19h19_72 (chainL697k19h19_73))))) (ChainAt.cons partL697k19h19_126 (ChainAt.cons partL697k19h19_127 (ChainAt.cons partL697k19h19_128 (ChainAt.cons partL697k19h19_129 (ChainAt.cons partL697k19h19_130 (ChainAt.cons partL697k19h19_131 (ChainAt.cons partL697k19h19_132 (ChainAt.cons partL697k19h19_133 (chainL697k19h19_134)))))))))

private theorem chainL697k19h19_13 : ChainAt false policyL697k19h19 19 19 87086 0 1000000 :=
  ChainAt.split (mid:=96374) (ChainAt.cons partL697k19h19_14 (ChainAt.cons partL697k19h19_15 (ChainAt.cons partL697k19h19_16 (ChainAt.cons partL697k19h19_17 (ChainAt.cons partL697k19h19_18 (chainL697k19h19_19)))))) (ChainAt.cons partL697k19h19_64 (ChainAt.cons partL697k19h19_65 (ChainAt.cons partL697k19h19_66 (ChainAt.cons partL697k19h19_67 (chainL697k19h19_68)))))

private theorem coverL697k19h19 : Covers false policyL697k19h19 19 19 :=
  ChainAt.cons partL697k19h19_0 (ChainAt.cons partL697k19h19_1 (ChainAt.cons partL697k19h19_2 (ChainAt.cons partL697k19h19_3 (ChainAt.cons partL697k19h19_4 (ChainAt.cons partL697k19h19_5 (ChainAt.cons partL697k19h19_6 (ChainAt.cons partL697k19h19_7 (ChainAt.cons partL697k19h19_8 (ChainAt.cons partL697k19h19_9 (ChainAt.cons partL697k19h19_10 (ChainAt.cons partL697k19h19_11 (ChainAt.cons partL697k19h19_12 (chainL697k19h19_13)))))))))))))

theorem rangeL697k19h19 : Section 697 702 19 19 :=
  section_of (p:=9487) (u:=101975) (P:=46310) coverL697k19h19 tollL697k19h19 gainL697k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
