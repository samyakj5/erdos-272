module

public import Conjectures.Erdos272.RiseForceChain

/-! Refined column bounds for boards 632 to 646, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP632k19h19 : Mid.Policy := ⟨632, 646, 8, 5, 10507, 99406, false⟩

private theorem gainP632k19h19 : WorstPoint.Gram.checkGain false 19 39842 632 15 = true := by
  decide +kernel

private theorem tollP632k19h19 : WorstPoint.hitToll policyP632k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP632k19h19_0 : entry false policyP632k19h19 19 19 254000 163929 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP632k19h19_1 : entry false policyP632k19h19 19 19 163929 144412 4 1622727 0 1000000 = true := by
  decide +kernel

private theorem partP632k19h19_2 : entry false policyP632k19h19 19 19 144412 135474 4 1523265 0 1000000 = true := by
  decide +kernel

private theorem partP632k19h19_3 : entry false policyP632k19h19 19 19 135474 131186 5 1475473 0 1000000 = true := by
  decide +kernel

private theorem partP632k19h19_4 : entry false policyP632k19h19 19 19 131186 128701 5 1451987 0 1000000 = true := by
  decide +kernel

private theorem partP632k19h19_5 : entry false policyP632k19h19 19 19 128701 127261 5 1438199 0 1000000 = true := by
  decide +kernel

private theorem partP632k19h19_6 : entry false policyP632k19h19 19 19 127261 126357 5 1430149 0 1000000 = true := by
  decide +kernel

private theorem partP632k19h19_7 : entry false policyP632k19h19 19 19 126357 125871 5 1425071 0 1000000 = true := by
  decide +kernel

private theorem partP632k19h19_8 : entry false policyP632k19h19 19 19 125871 125643 5 1422335 0 1000000 = true := by
  decide +kernel

private theorem partP632k19h19_10 : entry false policyP632k19h19 19 19 125643 116749 5 1421049 0 147357 = true := by
  decide +kernel

private theorem partP632k19h19_11 : entry false policyP632k19h19 19 19 116749 107079 5 1369945 0 147357 = true := by
  decide +kernel

private theorem partP632k19h19_12 : entry false policyP632k19h19 19 19 107079 101289 5 1312119 0 147357 = true := by
  decide +kernel

private theorem partP632k19h19_13 : entry false policyP632k19h19 19 19 101289 98036 5 1276239 0 147357 = true := by
  decide +kernel

private theorem partP632k19h19_14 : entry false policyP632k19h19 19 19 98036 96063 5 1255631 0 147357 = true := by
  decide +kernel

private theorem partP632k19h19_15 : entry false policyP632k19h19 19 19 96063 94942 5 1242963 0 147357 = true := by
  decide +kernel

private theorem partP632k19h19_16 : entry false policyP632k19h19 19 19 94942 94337 5 1235709 0 147357 = true := by
  decide +kernel

private theorem partP632k19h19_17 : entry false policyP632k19h19 19 19 94337 94066 5 1231775 0 147357 = true := by
  decide +kernel

private theorem partP632k19h19_19 : entry false policyP632k19h19 19 19 94066 89926 5 1230009 0 73678 = true := by
  decide +kernel

private theorem partP632k19h19_20 : entry false policyP632k19h19 19 19 89926 87564 5 1202709 0 73678 = true := by
  decide +kernel

private theorem partP632k19h19_21 : entry false policyP632k19h19 19 19 87564 86174 5 1186851 0 73678 = true := by
  decide +kernel

private theorem partP632k19h19_22 : entry false policyP632k19h19 19 19 86174 85424 5 1177419 0 73678 = true := by
  decide +kernel

private theorem partP632k19h19_23 : entry false policyP632k19h19 19 19 85424 85045 5 1172297 0 73678 = true := by
  decide +kernel

private theorem partP632k19h19_25 : entry false policyP632k19h19 19 19 85045 82512 5 1169701 0 36839 = true := by
  decide +kernel

private theorem partP632k19h19_26 : entry false policyP632k19h19 19 19 82512 81041 5 1152199 0 36839 = true := by
  decide +kernel

private theorem partP632k19h19_27 : entry false policyP632k19h19 19 19 81041 79306 5 1141910 0 36839 = true := by
  decide +kernel

private theorem partP632k19h19_28 : entry false policyP632k19h19 19 19 79306 76788 5 1129654 0 36839 = true := by
  decide +kernel

private theorem partP632k19h19_29 : entry false policyP632k19h19 19 19 76788 73156 5 1111626 0 36839 = true := by
  decide +kernel

private theorem partP632k19h19_30 : entry false policyP632k19h19 19 19 73156 67730 5 1085096 0 36839 = true := by
  decide +kernel

private theorem partP632k19h19_31 : entry false policyP632k19h19 19 19 67730 59825 5 1044200 0 36839 = true := by
  decide +kernel

private theorem partP632k19h19_32 : entry false policyP632k19h19 19 19 59825 48076 4 981566 0 36839 = true := by
  decide +kernel

private theorem partP632k19h19_33 : entry false policyP632k19h19 19 19 48076 29672 4 880250 0 36839 = true := by
  decide +kernel

private theorem partP632k19h19_34 : entry false policyP632k19h19 19 19 29672 0 4 692224 0 36839 = true := by
  decide +kernel

private theorem chainP632k19h19_27 : ChainAt false policyP632k19h19 19 19 81041 0 36839 :=
  ChainAt.cons partP632k19h19_27 (ChainAt.cons partP632k19h19_28 (ChainAt.cons partP632k19h19_29 (ChainAt.cons partP632k19h19_30 (ChainAt.cons partP632k19h19_31 (ChainAt.cons partP632k19h19_32 (ChainAt.cons partP632k19h19_33 (ChainAt.endAt partP632k19h19_34)))))))

private theorem partP632k19h19_35 : entry false policyP632k19h19 19 19 85045 83114 5 1111983 36839 73678 = true := by
  decide +kernel

private theorem partP632k19h19_36 : entry false policyP632k19h19 19 19 83114 81980 5 1096949 36839 73678 = true := by
  decide +kernel

private theorem partP632k19h19_37 : entry false policyP632k19h19 19 19 81980 81228 5 1088017 36839 73678 = true := by
  decide +kernel

private theorem partP632k19h19_38 : entry false policyP632k19h19 19 19 81228 80842 5 1082049 36839 73678 = true := by
  decide +kernel

private theorem partP632k19h19_39 : entry false policyP632k19h19 19 19 80842 80477 5 1078972 36839 73678 = true := by
  decide +kernel

private theorem partP632k19h19_40 : entry false policyP632k19h19 19 19 80477 79946 5 1076052 36839 73678 = true := by
  decide +kernel

private theorem partP632k19h19_41 : entry false policyP632k19h19 19 19 79946 79206 5 1071792 36839 73678 = true := by
  decide +kernel

private theorem partP632k19h19_42 : entry false policyP632k19h19 19 19 79206 78137 5 1065824 36839 73678 = true := by
  decide +kernel

private theorem partP632k19h19_43 : entry false policyP632k19h19 19 19 78137 76625 5 1057138 36839 73678 = true := by
  decide +kernel

private theorem partP632k19h19_44 : entry false policyP632k19h19 19 19 76625 74451 5 1044720 36839 73678 = true := by
  decide +kernel

private theorem partP632k19h19_45 : entry false policyP632k19h19 19 19 74451 71322 5 1026580 36839 73678 = true := by
  decide +kernel

private theorem partP632k19h19_46 : entry false policyP632k19h19 19 19 71322 66689 5 999846 36839 73678 = true := by
  decide +kernel

private theorem partP632k19h19_47 : entry false policyP632k19h19 19 19 66689 59981 5 958774 36839 73678 = true := by
  decide +kernel

private theorem partP632k19h19_48 : entry false policyP632k19h19 19 19 59981 50102 5 895666 36839 73678 = true := by
  decide +kernel

private theorem partP632k19h19_49 : entry false policyP632k19h19 19 19 50102 35154 5 792664 36839 73678 = true := by
  decide +kernel

private theorem partP632k19h19_50 : entry false policyP632k19h19 19 19 35154 11627 5 599546 36839 73678 = true := by
  decide +kernel

private theorem chainP632k19h19_51 : ChainAt false policyP632k19h19 19 19 11627 36839 73678 :=
  ChainAt.close (by decide +kernel : min 73678 (Maple.exteriorCost 11627) < 36839)

private theorem chainP632k19h19_37 : ChainAt false policyP632k19h19 19 19 81980 36839 73678 :=
  ChainAt.cons partP632k19h19_37 (ChainAt.cons partP632k19h19_38 (ChainAt.cons partP632k19h19_39 (ChainAt.cons partP632k19h19_40 (ChainAt.cons partP632k19h19_41 (ChainAt.cons partP632k19h19_42 (ChainAt.cons partP632k19h19_43 (ChainAt.cons partP632k19h19_44 (ChainAt.cons partP632k19h19_45 (ChainAt.cons partP632k19h19_46 (ChainAt.cons partP632k19h19_47 (ChainAt.cons partP632k19h19_48 (ChainAt.cons partP632k19h19_49 (ChainAt.cons partP632k19h19_50 (chainP632k19h19_51))))))))))))))

private theorem chainP632k19h19_24 : ChainAt false policyP632k19h19 19 19 85045 0 73678 :=
  ChainAt.split (mid:=36839) (ChainAt.cons partP632k19h19_25 (ChainAt.cons partP632k19h19_26 (chainP632k19h19_27))) (ChainAt.cons partP632k19h19_35 (ChainAt.cons partP632k19h19_36 (chainP632k19h19_37)))

private theorem partP632k19h19_52 : entry false policyP632k19h19 19 19 94066 90848 5 1118725 73678 147357 = true := by
  decide +kernel

private theorem partP632k19h19_53 : entry false policyP632k19h19 19 19 90848 89010 5 1091759 73678 147357 = true := by
  decide +kernel

private theorem partP632k19h19_54 : entry false policyP632k19h19 19 19 89010 87670 5 1076003 73678 147357 = true := by
  decide +kernel

private theorem partP632k19h19_55 : entry false policyP632k19h19 19 19 87670 86795 5 1064347 73678 147357 = true := by
  decide +kernel

private theorem partP632k19h19_56 : entry false policyP632k19h19 19 19 86795 86277 5 1056653 73678 147357 = true := by
  decide +kernel

private theorem partP632k19h19_57 : entry false policyP632k19h19 19 19 86277 85979 5 1052069 73678 147357 = true := by
  decide +kernel

private theorem partP632k19h19_59 : entry false policyP632k19h19 19 19 85979 83756 5 1049421 73678 110517 = true := by
  decide +kernel

private theorem partP632k19h19_60 : entry false policyP632k19h19 19 19 83756 82314 5 1029413 73678 110517 = true := by
  decide +kernel

private theorem partP632k19h19_61 : entry false policyP632k19h19 19 19 82314 81334 5 1016187 73678 110517 = true := by
  decide +kernel

private theorem partP632k19h19_62 : entry false policyP632k19h19 19 19 81334 80756 5 1007083 73678 110517 = true := by
  decide +kernel

private theorem partP632k19h19_63 : entry false policyP632k19h19 19 19 80756 80416 5 1001667 73678 110517 = true := by
  decide +kernel

private theorem partP632k19h19_65 : entry false policyP632k19h19 19 19 80416 78948 5 998465 73678 92097 = true := by
  decide +kernel

private theorem partP632k19h19_66 : entry false policyP632k19h19 19 19 78948 77097 5 984498 73678 92097 = true := by
  decide +kernel

private theorem partP632k19h19_67 : entry false policyP632k19h19 19 19 77097 74382 5 966548 73678 92097 = true := by
  decide +kernel

private theorem partP632k19h19_68 : entry false policyP632k19h19 19 19 74382 70469 5 939482 73678 92097 = true := by
  decide +kernel

private theorem partP632k19h19_69 : entry false policyP632k19h19 19 19 70469 64639 5 898750 73678 92097 = true := by
  decide +kernel

private theorem partP632k19h19_70 : entry false policyP632k19h19 19 19 64639 55917 5 833576 73678 92097 = true := by
  decide +kernel

private theorem partP632k19h19_71 : entry false policyP632k19h19 19 19 55917 42522 5 722362 73678 92097 = true := by
  decide +kernel

private theorem partP632k19h19_72 : entry false policyP632k19h19 19 19 42522 19846 5 486178 73678 92097 = true := by
  decide +kernel

private theorem chainP632k19h19_73 : ChainAt false policyP632k19h19 19 19 19846 73678 92097 :=
  ChainAt.close (by decide +kernel : min 92097 (Maple.exteriorCost 19846) < 73678)

private theorem partP632k19h19_74 : entry false policyP632k19h19 19 19 80416 78523 5 951469 92097 110517 = true := by
  decide +kernel

private theorem partP632k19h19_75 : entry false policyP632k19h19 19 19 78523 76675 5 931384 92097 110517 = true := by
  decide +kernel

private theorem partP632k19h19_76 : entry false policyP632k19h19 19 19 76675 73958 5 911240 92097 110517 = true := by
  decide +kernel

private theorem partP632k19h19_77 : entry false policyP632k19h19 19 19 73958 69870 5 880562 92097 110517 = true := by
  decide +kernel

private theorem partP632k19h19_78 : entry false policyP632k19h19 19 19 69870 63725 5 831656 92097 110517 = true := by
  decide +kernel

private theorem partP632k19h19_79 : entry false policyP632k19h19 19 19 63725 54346 5 750202 92097 110517 = true := by
  decide +kernel

private theorem partP632k19h19_80 : entry false policyP632k19h19 19 19 54346 39169 5 595668 92097 110517 = true := by
  decide +kernel

private theorem chainP632k19h19_81 : ChainAt false policyP632k19h19 19 19 39169 92097 110517 :=
  ChainAt.close (by decide +kernel : min 110517 (Maple.exteriorCost 39169) < 92097)

private theorem chainP632k19h19_64 : ChainAt false policyP632k19h19 19 19 80416 73678 110517 :=
  ChainAt.split (mid:=92097) (ChainAt.cons partP632k19h19_65 (ChainAt.cons partP632k19h19_66 (ChainAt.cons partP632k19h19_67 (ChainAt.cons partP632k19h19_68 (ChainAt.cons partP632k19h19_69 (ChainAt.cons partP632k19h19_70 (ChainAt.cons partP632k19h19_71 (ChainAt.cons partP632k19h19_72 (chainP632k19h19_73))))))))) (ChainAt.cons partP632k19h19_74 (ChainAt.cons partP632k19h19_75 (ChainAt.cons partP632k19h19_76 (ChainAt.cons partP632k19h19_77 (ChainAt.cons partP632k19h19_78 (ChainAt.cons partP632k19h19_79 (ChainAt.cons partP632k19h19_80 (chainP632k19h19_81))))))))

private theorem chainP632k19h19_60 : ChainAt false policyP632k19h19 19 19 83756 73678 110517 :=
  ChainAt.cons partP632k19h19_60 (ChainAt.cons partP632k19h19_61 (ChainAt.cons partP632k19h19_62 (ChainAt.cons partP632k19h19_63 (chainP632k19h19_64))))

private theorem partP632k19h19_82 : entry false policyP632k19h19 19 19 85979 83087 5 959345 110517 147357 = true := by
  decide +kernel

private theorem partP632k19h19_83 : entry false policyP632k19h19 19 19 83087 81028 5 927167 110517 147357 = true := by
  decide +kernel

private theorem partP632k19h19_84 : entry false policyP632k19h19 19 19 81028 79425 5 903329 110517 147357 = true := by
  decide +kernel

private theorem partP632k19h19_85 : entry false policyP632k19h19 19 19 79425 78333 5 884175 110517 147357 = true := by
  decide +kernel

private theorem partP632k19h19_86 : entry false policyP632k19h19 19 19 78333 77494 5 870803 110517 147357 = true := by
  decide +kernel

private theorem partP632k19h19_87 : entry false policyP632k19h19 19 19 77494 76567 5 860336 110517 147357 = true := by
  decide +kernel

private theorem partP632k19h19_88 : entry false policyP632k19h19 19 19 76567 75149 5 848568 110517 147357 = true := by
  decide +kernel

private theorem partP632k19h19_89 : entry false policyP632k19h19 19 19 75149 73052 5 830126 110517 147357 = true := by
  decide +kernel

private theorem partP632k19h19_90 : entry false policyP632k19h19 19 19 73052 69840 5 801774 110517 147357 = true := by
  decide +kernel

private theorem partP632k19h19_91 : entry false policyP632k19h19 19 19 69840 64873 5 755422 110517 147357 = true := by
  decide +kernel

private theorem partP632k19h19_92 : entry false policyP632k19h19 19 19 64873 56289 5 674444 110517 147357 = true := by
  decide +kernel

private theorem partP632k19h19_93 : entry false policyP632k19h19 19 19 56289 39050 5 479860 110517 147357 = true := by
  decide +kernel

private theorem chainP632k19h19_94 : ChainAt false policyP632k19h19 19 19 39050 110517 147357 :=
  ChainAt.close (by decide +kernel : min 147357 (Maple.exteriorCost 39050) < 110517)

private theorem chainP632k19h19_83 : ChainAt false policyP632k19h19 19 19 83087 110517 147357 :=
  ChainAt.cons partP632k19h19_83 (ChainAt.cons partP632k19h19_84 (ChainAt.cons partP632k19h19_85 (ChainAt.cons partP632k19h19_86 (ChainAt.cons partP632k19h19_87 (ChainAt.cons partP632k19h19_88 (ChainAt.cons partP632k19h19_89 (ChainAt.cons partP632k19h19_90 (ChainAt.cons partP632k19h19_91 (ChainAt.cons partP632k19h19_92 (ChainAt.cons partP632k19h19_93 (chainP632k19h19_94)))))))))))

private theorem chainP632k19h19_58 : ChainAt false policyP632k19h19 19 19 85979 73678 147357 :=
  ChainAt.split (mid:=110517) (ChainAt.cons partP632k19h19_59 (chainP632k19h19_60)) (ChainAt.cons partP632k19h19_82 (chainP632k19h19_83))

private theorem chainP632k19h19_18 : ChainAt false policyP632k19h19 19 19 94066 0 147357 :=
  ChainAt.split (mid:=73678) (ChainAt.cons partP632k19h19_19 (ChainAt.cons partP632k19h19_20 (ChainAt.cons partP632k19h19_21 (ChainAt.cons partP632k19h19_22 (ChainAt.cons partP632k19h19_23 (chainP632k19h19_24)))))) (ChainAt.cons partP632k19h19_52 (ChainAt.cons partP632k19h19_53 (ChainAt.cons partP632k19h19_54 (ChainAt.cons partP632k19h19_55 (ChainAt.cons partP632k19h19_56 (ChainAt.cons partP632k19h19_57 (chainP632k19h19_58)))))))

private theorem chainP632k19h19_13 : ChainAt false policyP632k19h19 19 19 101289 0 147357 :=
  ChainAt.cons partP632k19h19_13 (ChainAt.cons partP632k19h19_14 (ChainAt.cons partP632k19h19_15 (ChainAt.cons partP632k19h19_16 (ChainAt.cons partP632k19h19_17 (chainP632k19h19_18)))))

private theorem partP632k19h19_95 : entry false policyP632k19h19 19 19 125643 114564 5 1256189 147357 1000000 = true := by
  decide +kernel

private theorem partP632k19h19_96 : entry false policyP632k19h19 19 19 114564 106123 5 1158743 147357 1000000 = true := by
  decide +kernel

private theorem partP632k19h19_97 : entry false policyP632k19h19 19 19 106123 98855 5 1076355 147357 1000000 = true := by
  decide +kernel

private theorem partP632k19h19_98 : entry false policyP632k19h19 19 19 98855 92828 5 997687 147357 1000000 = true := by
  decide +kernel

private theorem partP632k19h19_99 : entry false policyP632k19h19 19 19 92828 87475 5 925011 147357 1000000 = true := by
  decide +kernel

private theorem partP632k19h19_100 : entry false policyP632k19h19 19 19 87475 82361 5 852533 147357 1000000 = true := by
  decide +kernel

private theorem partP632k19h19_101 : entry false policyP632k19h19 19 19 82361 77250 5 773075 147357 1000000 = true := by
  decide +kernel

private theorem partP632k19h19_102 : entry false policyP632k19h19 19 19 77250 71464 5 677389 147357 1000000 = true := by
  decide +kernel

private theorem partP632k19h19_103 : entry false policyP632k19h19 19 19 71464 60437 5 524684 147357 1000000 = true := by
  decide +kernel

private theorem chainP632k19h19_104 : ChainAt false policyP632k19h19 19 19 60437 147357 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 60437) < 147357)

private theorem chainP632k19h19_98 : ChainAt false policyP632k19h19 19 19 98855 147357 1000000 :=
  ChainAt.cons partP632k19h19_98 (ChainAt.cons partP632k19h19_99 (ChainAt.cons partP632k19h19_100 (ChainAt.cons partP632k19h19_101 (ChainAt.cons partP632k19h19_102 (ChainAt.cons partP632k19h19_103 (chainP632k19h19_104))))))

private theorem chainP632k19h19_9 : ChainAt false policyP632k19h19 19 19 125643 0 1000000 :=
  ChainAt.split (mid:=147357) (ChainAt.cons partP632k19h19_10 (ChainAt.cons partP632k19h19_11 (ChainAt.cons partP632k19h19_12 (chainP632k19h19_13)))) (ChainAt.cons partP632k19h19_95 (ChainAt.cons partP632k19h19_96 (ChainAt.cons partP632k19h19_97 (chainP632k19h19_98))))

private theorem coverP632k19h19 : Covers false policyP632k19h19 19 19 :=
  ChainAt.cons partP632k19h19_0 (ChainAt.cons partP632k19h19_1 (ChainAt.cons partP632k19h19_2 (ChainAt.cons partP632k19h19_3 (ChainAt.cons partP632k19h19_4 (ChainAt.cons partP632k19h19_5 (ChainAt.cons partP632k19h19_6 (ChainAt.cons partP632k19h19_7 (ChainAt.cons partP632k19h19_8 (chainP632k19h19_9)))))))))

theorem rangeP632k19h19 : Section false 632 646 19 19 :=
  section_of (p:=10507) (u:=99406) (P:=39842) coverP632k19h19 tollP632k19h19 gainP632k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseForceCheck
