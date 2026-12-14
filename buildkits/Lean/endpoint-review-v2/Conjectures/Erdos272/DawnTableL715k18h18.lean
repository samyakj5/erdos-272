module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 715 to 739, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL715k18h18 : Mid.Policy := ⟨715, 739, 8, 5, 8911, 100133, false⟩

private theorem gainL715k18h18 : WorstPoint.Gram.checkGain true 17 43228 715 25 = true := by
  decide +kernel

private theorem tollL715k18h18 : WorstPoint.hitToll policyL715k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL715k18h18_0 : entry false policyL715k18h18 18 18 254000 139986 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_1 : entry false policyL715k18h18 18 18 139986 117790 4 1499791 0 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_2 : entry false policyL715k18h18 18 18 117790 100756 4 1376023 0 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_3 : entry false policyL715k18h18 18 18 100756 90083 4 1272885 0 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_4 : entry false policyL715k18h18 18 18 90083 83757 4 1203755 0 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_5 : entry false policyL715k18h18 18 18 83757 79913 4 1160835 0 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_6 : entry false policyL715k18h18 18 18 79913 77594 4 1133957 0 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_7 : entry false policyL715k18h18 18 18 77594 75903 4 1117429 0 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_8 : entry false policyL715k18h18 18 18 75903 74917 4 1105221 0 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_9 : entry false policyL715k18h18 18 18 74917 74310 4 1098041 0 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_10 : entry false policyL715k18h18 18 18 74310 73904 4 1093597 0 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_11 : entry false policyL715k18h18 18 18 73904 73651 5 1090613 0 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_13 : entry false policyL715k18h18 18 18 73651 68928 5 1088751 0 80061 = true := by
  decide +kernel

private theorem partL715k18h18_14 : entry false policyL715k18h18 18 18 68928 66024 5 1053367 0 80061 = true := by
  decide +kernel

private theorem partL715k18h18_15 : entry false policyL715k18h18 18 18 66024 64115 5 1031007 0 80061 = true := by
  decide +kernel

private theorem partL715k18h18_16 : entry false policyL715k18h18 18 18 64115 62969 5 1016039 0 80061 = true := by
  decide +kernel

private theorem partL715k18h18_17 : entry false policyL715k18h18 18 18 62969 62301 5 1006947 0 80061 = true := by
  decide +kernel

private theorem partL715k18h18_18 : entry false policyL715k18h18 18 18 62301 61652 5 1001609 0 80061 = true := by
  decide +kernel

private theorem partL715k18h18_19 : entry false policyL715k18h18 18 18 61652 61186 5 996395 0 80061 = true := by
  decide +kernel

private theorem partL715k18h18_20 : entry false policyL715k18h18 18 18 61186 60942 5 992635 0 80061 = true := by
  decide +kernel

private theorem partL715k18h18_22 : entry false policyL715k18h18 18 18 60942 58449 5 990659 0 40030 = true := by
  decide +kernel

private theorem partL715k18h18_23 : entry false policyL715k18h18 18 18 58449 56972 5 970251 0 40030 = true := by
  decide +kernel

private theorem partL715k18h18_24 : entry false policyL715k18h18 18 18 56972 56011 5 957955 0 40030 = true := by
  decide +kernel

private theorem partL715k18h18_25 : entry false policyL715k18h18 18 18 56011 55403 5 949867 0 40030 = true := by
  decide +kernel

private theorem partL715k18h18_26 : entry false policyL715k18h18 18 18 55403 54935 5 944715 0 40030 = true := by
  decide +kernel

private theorem partL715k18h18_27 : entry false policyL715k18h18 18 18 54935 54598 5 940731 0 40030 = true := by
  decide +kernel

private theorem partL715k18h18_29 : entry false policyL715k18h18 18 18 54598 53011 5 937851 0 20015 = true := by
  decide +kernel

private theorem partL715k18h18_30 : entry false policyL715k18h18 18 18 53011 51008 4 924166 0 20015 = true := by
  decide +kernel

private theorem partL715k18h18_31 : entry false policyL715k18h18 18 18 51008 47199 4 906600 0 20015 = true := by
  decide +kernel

private theorem partL715k18h18_32 : entry false policyL715k18h18 18 18 47199 40038 4 872214 0 20015 = true := by
  decide +kernel

private theorem partL715k18h18_33 : entry false policyL715k18h18 18 18 40038 26251 4 803580 0 20015 = true := by
  decide +kernel

private theorem partL715k18h18_34 : entry false policyL715k18h18 18 18 26251 0 4 651288 0 20015 = true := by
  decide +kernel

private theorem partL715k18h18_35 : entry false policyL715k18h18 18 18 54598 53873 5 937851 20015 40030 = true := by
  decide +kernel

private theorem partL715k18h18_36 : entry false policyL715k18h18 18 18 53873 52792 4 931624 20015 40030 = true := by
  decide +kernel

private theorem partL715k18h18_37 : entry false policyL715k18h18 18 18 52792 50822 4 922262 20015 40030 = true := by
  decide +kernel

private theorem partL715k18h18_38 : entry false policyL715k18h18 18 18 50822 47087 4 904950 20015 40030 = true := by
  decide +kernel

private theorem partL715k18h18_39 : entry false policyL715k18h18 18 18 47087 40041 4 871182 20015 40030 = true := by
  decide +kernel

private theorem partL715k18h18_40 : entry false policyL715k18h18 18 18 40041 26573 4 803610 20015 40030 = true := by
  decide +kernel

private theorem partL715k18h18_41 : entry false policyL715k18h18 18 18 26573 0 4 655250 20015 40030 = true := by
  decide +kernel

private theorem chainL715k18h18_28 : ChainAt false policyL715k18h18 18 18 54598 0 40030 :=
  ChainAt.split (mid:=20015) (ChainAt.cons partL715k18h18_29 (ChainAt.cons partL715k18h18_30 (ChainAt.cons partL715k18h18_31 (ChainAt.cons partL715k18h18_32 (ChainAt.cons partL715k18h18_33 (ChainAt.endAt partL715k18h18_34)))))) (ChainAt.cons partL715k18h18_35 (ChainAt.cons partL715k18h18_36 (ChainAt.cons partL715k18h18_37 (ChainAt.cons partL715k18h18_38 (ChainAt.cons partL715k18h18_39 (ChainAt.cons partL715k18h18_40 (ChainAt.endAt partL715k18h18_41)))))))

private theorem chainL715k18h18_27 : ChainAt false policyL715k18h18 18 18 54935 0 40030 :=
  ChainAt.cons partL715k18h18_27 (chainL715k18h18_28)

private theorem partL715k18h18_42 : entry false policyL715k18h18 18 18 60942 60069 5 990659 40030 80061 = true := by
  decide +kernel

private theorem partL715k18h18_43 : entry false policyL715k18h18 18 18 60069 59540 5 983561 40030 80061 = true := by
  decide +kernel

private theorem partL715k18h18_44 : entry false policyL715k18h18 18 18 59540 59226 5 979235 40030 80061 = true := by
  decide +kernel

private theorem partL715k18h18_46 : entry false policyL715k18h18 18 18 59226 57666 5 976657 40030 60045 = true := by
  decide +kernel

private theorem partL715k18h18_47 : entry false policyL715k18h18 18 18 57666 56625 5 963751 40030 60045 = true := by
  decide +kernel

private theorem partL715k18h18_48 : entry false policyL715k18h18 18 18 56625 55901 5 955043 40030 60045 = true := by
  decide +kernel

private theorem partL715k18h18_49 : entry false policyL715k18h18 18 18 55901 55333 5 948937 40030 60045 = true := by
  decide +kernel

private theorem partL715k18h18_50 : entry false policyL715k18h18 18 18 55333 54976 5 944121 40030 60045 = true := by
  decide +kernel

private theorem partL715k18h18_51 : entry false policyL715k18h18 18 18 54976 54707 5 941081 40030 60045 = true := by
  decide +kernel

private theorem partL715k18h18_52 : entry false policyL715k18h18 18 18 54707 54308 4 938782 40030 60045 = true := by
  decide +kernel

private theorem partL715k18h18_53 : entry false policyL715k18h18 18 18 54308 53583 4 935364 40030 60045 = true := by
  decide +kernel

private theorem partL715k18h18_54 : entry false policyL715k18h18 18 18 53583 52276 4 929122 40030 60045 = true := by
  decide +kernel

private theorem partL715k18h18_55 : entry false policyL715k18h18 18 18 52276 49872 4 917758 40030 60045 = true := by
  decide +kernel

private theorem partL715k18h18_56 : entry false policyL715k18h18 18 18 49872 45366 4 896482 40030 60045 = true := by
  decide +kernel

private theorem partL715k18h18_57 : entry false policyL715k18h18 18 18 45366 36828 4 855172 40030 60045 = true := by
  decide +kernel

private theorem partL715k18h18_58 : entry false policyL715k18h18 18 18 36828 20325 4 770826 40030 60045 = true := by
  decide +kernel

private theorem partL715k18h18_59 : entry false policyL715k18h18 18 18 20325 0 3 573464 40030 60045 = true := by
  decide +kernel

private theorem chainL715k18h18_47 : ChainAt false policyL715k18h18 18 18 57666 40030 60045 :=
  ChainAt.cons partL715k18h18_47 (ChainAt.cons partL715k18h18_48 (ChainAt.cons partL715k18h18_49 (ChainAt.cons partL715k18h18_50 (ChainAt.cons partL715k18h18_51 (ChainAt.cons partL715k18h18_52 (ChainAt.cons partL715k18h18_53 (ChainAt.cons partL715k18h18_54 (ChainAt.cons partL715k18h18_55 (ChainAt.cons partL715k18h18_56 (ChainAt.cons partL715k18h18_57 (ChainAt.cons partL715k18h18_58 (ChainAt.endAt partL715k18h18_59))))))))))))

private theorem partL715k18h18_60 : entry false policyL715k18h18 18 18 59226 58102 5 976657 60045 80061 = true := by
  decide +kernel

private theorem partL715k18h18_61 : entry false policyL715k18h18 18 18 58102 57312 5 967377 60045 80061 = true := by
  decide +kernel

private theorem partL715k18h18_62 : entry false policyL715k18h18 18 18 57312 56773 5 960799 60045 80061 = true := by
  decide +kernel

private theorem partL715k18h18_63 : entry false policyL715k18h18 18 18 56773 56364 5 956285 60045 80061 = true := by
  decide +kernel

private theorem partL715k18h18_64 : entry false policyL715k18h18 18 18 56364 56065 5 952847 60045 80061 = true := by
  decide +kernel

private theorem partL715k18h18_65 : entry false policyL715k18h18 18 18 56065 55845 5 950323 60045 80061 = true := by
  decide +kernel

private theorem partL715k18h18_66 : entry false policyL715k18h18 18 18 55845 55569 5 948463 60045 80061 = true := by
  decide +kernel

private theorem partL715k18h18_68 : entry false policyL715k18h18 18 18 55569 54455 5 946125 60045 70053 = true := by
  decide +kernel

private theorem partL715k18h18_69 : entry false policyL715k18h18 18 18 54455 52974 4 936624 60045 70053 = true := by
  decide +kernel

private theorem partL715k18h18_70 : entry false policyL715k18h18 18 18 52974 50257 4 923844 60045 70053 = true := by
  decide +kernel

private theorem partL715k18h18_71 : entry false policyL715k18h18 18 18 50257 45149 4 899924 60045 70053 = true := by
  decide +kernel

private theorem partL715k18h18_72 : entry false policyL715k18h18 18 18 45149 35440 4 853132 60045 70053 = true := by
  decide +kernel

private theorem partL715k18h18_73 : entry false policyL715k18h18 18 18 35440 16064 4 756222 60045 70053 = true := by
  decide +kernel

private theorem chainL715k18h18_74 : ChainAt false policyL715k18h18 18 18 16064 60045 70053 :=
  ChainAt.close (by decide +kernel : min 70053 (Maple.exteriorCost 16064) < 60045)

private theorem partL715k18h18_75 : entry false policyL715k18h18 18 18 55569 54398 5 946125 70053 80061 = true := by
  decide +kernel

private theorem partL715k18h18_76 : entry false policyL715k18h18 18 18 54398 52634 4 936136 70053 80061 = true := by
  decide +kernel

private theorem partL715k18h18_77 : entry false policyL715k18h18 18 18 52634 49375 4 920886 70053 80061 = true := by
  decide +kernel

private theorem partL715k18h18_78 : entry false policyL715k18h18 18 18 49375 43186 4 892020 70053 80061 = true := by
  decide +kernel

private theorem partL715k18h18_79 : entry false policyL715k18h18 18 18 43186 31300 4 834450 70053 80061 = true := by
  decide +kernel

private theorem chainL715k18h18_80 : ChainAt false policyL715k18h18 18 18 31300 70053 80061 :=
  ChainAt.close (by decide +kernel : min 80061 (Maple.exteriorCost 31300) < 70053)

private theorem chainL715k18h18_67 : ChainAt false policyL715k18h18 18 18 55569 60045 80061 :=
  ChainAt.split (mid:=70053) (ChainAt.cons partL715k18h18_68 (ChainAt.cons partL715k18h18_69 (ChainAt.cons partL715k18h18_70 (ChainAt.cons partL715k18h18_71 (ChainAt.cons partL715k18h18_72 (ChainAt.cons partL715k18h18_73 (chainL715k18h18_74))))))) (ChainAt.cons partL715k18h18_75 (ChainAt.cons partL715k18h18_76 (ChainAt.cons partL715k18h18_77 (ChainAt.cons partL715k18h18_78 (ChainAt.cons partL715k18h18_79 (chainL715k18h18_80))))))

private theorem chainL715k18h18_61 : ChainAt false policyL715k18h18 18 18 58102 60045 80061 :=
  ChainAt.cons partL715k18h18_61 (ChainAt.cons partL715k18h18_62 (ChainAt.cons partL715k18h18_63 (ChainAt.cons partL715k18h18_64 (ChainAt.cons partL715k18h18_65 (ChainAt.cons partL715k18h18_66 (chainL715k18h18_67))))))

private theorem chainL715k18h18_45 : ChainAt false policyL715k18h18 18 18 59226 40030 80061 :=
  ChainAt.split (mid:=60045) (ChainAt.cons partL715k18h18_46 (chainL715k18h18_47)) (ChainAt.cons partL715k18h18_60 (chainL715k18h18_61))

private theorem chainL715k18h18_21 : ChainAt false policyL715k18h18 18 18 60942 0 80061 :=
  ChainAt.split (mid:=40030) (ChainAt.cons partL715k18h18_22 (ChainAt.cons partL715k18h18_23 (ChainAt.cons partL715k18h18_24 (ChainAt.cons partL715k18h18_25 (ChainAt.cons partL715k18h18_26 (chainL715k18h18_27)))))) (ChainAt.cons partL715k18h18_42 (ChainAt.cons partL715k18h18_43 (ChainAt.cons partL715k18h18_44 (chainL715k18h18_45))))

private theorem chainL715k18h18_13 : ChainAt false policyL715k18h18 18 18 73651 0 80061 :=
  ChainAt.cons partL715k18h18_13 (ChainAt.cons partL715k18h18_14 (ChainAt.cons partL715k18h18_15 (ChainAt.cons partL715k18h18_16 (ChainAt.cons partL715k18h18_17 (ChainAt.cons partL715k18h18_18 (ChainAt.cons partL715k18h18_19 (ChainAt.cons partL715k18h18_20 (chainL715k18h18_21))))))))

private theorem partL715k18h18_81 : entry false policyL715k18h18 18 18 73651 72009 5 1088751 80061 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_82 : entry false policyL715k18h18 18 18 72009 70743 5 1076581 80061 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_83 : entry false policyL715k18h18 18 18 70743 69807 5 1067105 80061 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_84 : entry false policyL715k18h18 18 18 69807 68852 5 1060043 80061 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_85 : entry false policyL715k18h18 18 18 68852 67874 5 1052789 80061 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_86 : entry false policyL715k18h18 18 18 67874 67175 5 1045307 80061 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_87 : entry false policyL715k18h18 18 18 67175 66594 5 1039927 80061 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_88 : entry false policyL715k18h18 18 18 66594 66168 5 1035435 80061 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_89 : entry false policyL715k18h18 18 18 66168 65804 5 1032127 80061 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_90 : entry false policyL715k18h18 18 18 65804 65490 5 1029293 80061 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_91 : entry false policyL715k18h18 18 18 65490 65257 5 1026843 80061 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_93 : entry false policyL715k18h18 18 18 65257 63293 5 1025019 80061 110213 = true := by
  decide +kernel

private theorem partL715k18h18_94 : entry false policyL715k18h18 18 18 63293 62005 5 1009527 80061 110213 = true := by
  decide +kernel

private theorem partL715k18h18_95 : entry false policyL715k18h18 18 18 62005 60911 5 999235 80061 110213 = true := by
  decide +kernel

private theorem partL715k18h18_96 : entry false policyL715k18h18 18 18 60911 60056 5 990409 80061 110213 = true := by
  decide +kernel

private theorem partL715k18h18_97 : entry false policyL715k18h18 18 18 60056 59484 5 983455 80061 110213 = true := by
  decide +kernel

private theorem partL715k18h18_98 : entry false policyL715k18h18 18 18 59484 59091 5 978775 80061 110213 = true := by
  decide +kernel

private theorem partL715k18h18_99 : entry false policyL715k18h18 18 18 59091 58816 5 975547 80061 110213 = true := by
  decide +kernel

private theorem partL715k18h18_100 : entry false policyL715k18h18 18 18 58816 58579 5 973283 80061 110213 = true := by
  decide +kernel

private theorem partL715k18h18_102 : entry false policyL715k18h18 18 18 58579 57179 5 971325 80061 95137 = true := by
  decide +kernel

private theorem partL715k18h18_103 : entry false policyL715k18h18 18 18 57179 56045 5 959687 80061 95137 = true := by
  decide +kernel

private theorem partL715k18h18_104 : entry false policyL715k18h18 18 18 56045 55183 5 950155 80061 95137 = true := by
  decide +kernel

private theorem partL715k18h18_105 : entry false policyL715k18h18 18 18 55183 54111 4 942844 80061 95137 = true := by
  decide +kernel

private theorem partL715k18h18_106 : entry false policyL715k18h18 18 18 54111 52148 4 933672 80061 95137 = true := by
  decide +kernel

private theorem partL715k18h18_107 : entry false policyL715k18h18 18 18 52148 48435 4 916638 80061 95137 = true := by
  decide +kernel

private theorem partL715k18h18_108 : entry false policyL715k18h18 18 18 48435 41211 4 883520 80061 95137 = true := by
  decide +kernel

private theorem partL715k18h18_109 : entry false policyL715k18h18 18 18 41211 25860 4 815220 80061 95137 = true := by
  decide +kernel

private theorem chainL715k18h18_110 : ChainAt false policyL715k18h18 18 18 25860 80061 95137 :=
  ChainAt.close (by decide +kernel : min 95137 (Maple.exteriorCost 25860) < 80061)

private theorem chainL715k18h18_109 : ChainAt false policyL715k18h18 18 18 41211 80061 95137 :=
  ChainAt.cons partL715k18h18_109 (chainL715k18h18_110)

private theorem partL715k18h18_111 : entry false policyL715k18h18 18 18 58579 56717 5 971325 95137 110213 = true := by
  decide +kernel

private theorem partL715k18h18_112 : entry false policyL715k18h18 18 18 56717 55050 5 955815 95137 110213 = true := by
  decide +kernel

private theorem partL715k18h18_113 : entry false policyL715k18h18 18 18 55050 53065 4 941710 95137 110213 = true := by
  decide +kernel

private theorem partL715k18h18_114 : entry false policyL715k18h18 18 18 53065 49276 4 924634 95137 110213 = true := by
  decide +kernel

private theorem partL715k18h18_115 : entry false policyL715k18h18 18 18 49276 41179 4 891128 95137 110213 = true := by
  decide +kernel

private theorem chainL715k18h18_116 : ChainAt false policyL715k18h18 18 18 41179 95137 110213 :=
  ChainAt.close (by decide +kernel : min 110213 (Maple.exteriorCost 41179) < 95137)

private theorem chainL715k18h18_101 : ChainAt false policyL715k18h18 18 18 58579 80061 110213 :=
  ChainAt.split (mid:=95137) (ChainAt.cons partL715k18h18_102 (ChainAt.cons partL715k18h18_103 (ChainAt.cons partL715k18h18_104 (ChainAt.cons partL715k18h18_105 (ChainAt.cons partL715k18h18_106 (ChainAt.cons partL715k18h18_107 (ChainAt.cons partL715k18h18_108 (chainL715k18h18_109)))))))) (ChainAt.cons partL715k18h18_111 (ChainAt.cons partL715k18h18_112 (ChainAt.cons partL715k18h18_113 (ChainAt.cons partL715k18h18_114 (ChainAt.cons partL715k18h18_115 (chainL715k18h18_116))))))

private theorem chainL715k18h18_95 : ChainAt false policyL715k18h18 18 18 62005 80061 110213 :=
  ChainAt.cons partL715k18h18_95 (ChainAt.cons partL715k18h18_96 (ChainAt.cons partL715k18h18_97 (ChainAt.cons partL715k18h18_98 (ChainAt.cons partL715k18h18_99 (ChainAt.cons partL715k18h18_100 (chainL715k18h18_101))))))

private theorem partL715k18h18_117 : entry false policyL715k18h18 18 18 65257 62750 5 1025019 110213 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_118 : entry false policyL715k18h18 18 18 62750 60357 5 1005201 110213 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_119 : entry false policyL715k18h18 18 18 60357 57365 5 985909 110213 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_120 : entry false policyL715k18h18 18 18 57365 53899 5 961241 110213 1000000 = true := by
  decide +kernel

private theorem partL715k18h18_121 : entry false policyL715k18h18 18 18 53899 48407 4 931848 110213 1000000 = true := by
  decide +kernel

private theorem chainL715k18h18_122 : ChainAt false policyL715k18h18 18 18 48407 110213 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 48407) < 110213)

private theorem chainL715k18h18_119 : ChainAt false policyL715k18h18 18 18 60357 110213 1000000 :=
  ChainAt.cons partL715k18h18_119 (ChainAt.cons partL715k18h18_120 (ChainAt.cons partL715k18h18_121 (chainL715k18h18_122)))

private theorem chainL715k18h18_92 : ChainAt false policyL715k18h18 18 18 65257 80061 1000000 :=
  ChainAt.split (mid:=110213) (ChainAt.cons partL715k18h18_93 (ChainAt.cons partL715k18h18_94 (chainL715k18h18_95))) (ChainAt.cons partL715k18h18_117 (ChainAt.cons partL715k18h18_118 (chainL715k18h18_119)))

private theorem chainL715k18h18_81 : ChainAt false policyL715k18h18 18 18 73651 80061 1000000 :=
  ChainAt.cons partL715k18h18_81 (ChainAt.cons partL715k18h18_82 (ChainAt.cons partL715k18h18_83 (ChainAt.cons partL715k18h18_84 (ChainAt.cons partL715k18h18_85 (ChainAt.cons partL715k18h18_86 (ChainAt.cons partL715k18h18_87 (ChainAt.cons partL715k18h18_88 (ChainAt.cons partL715k18h18_89 (ChainAt.cons partL715k18h18_90 (ChainAt.cons partL715k18h18_91 (chainL715k18h18_92)))))))))))

private theorem chainL715k18h18_12 : ChainAt false policyL715k18h18 18 18 73651 0 1000000 :=
  ChainAt.split (mid:=80061) (chainL715k18h18_13) (chainL715k18h18_81)

private theorem coverL715k18h18 : Covers false policyL715k18h18 18 18 :=
  ChainAt.cons partL715k18h18_0 (ChainAt.cons partL715k18h18_1 (ChainAt.cons partL715k18h18_2 (ChainAt.cons partL715k18h18_3 (ChainAt.cons partL715k18h18_4 (ChainAt.cons partL715k18h18_5 (ChainAt.cons partL715k18h18_6 (ChainAt.cons partL715k18h18_7 (ChainAt.cons partL715k18h18_8 (ChainAt.cons partL715k18h18_9 (ChainAt.cons partL715k18h18_10 (ChainAt.cons partL715k18h18_11 (chainL715k18h18_12))))))))))))

theorem rangeL715k18h18 : Section 715 739 18 18 :=
  section_of (p:=8911) (u:=100133) (P:=43228) coverL715k18h18 tollL715k18h18 gainL715k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
