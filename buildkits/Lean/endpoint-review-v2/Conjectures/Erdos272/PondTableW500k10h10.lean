module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 574, witness sizes 10 to 10. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW500k10h10 : Mid.Policy := ⟨500, 574, 37, 10, 8655, 91474, false⟩

private theorem gainW500k10h10 : WorstPoint.Gram.checkGain false 10 17770 500 75 = true := by
  decide +kernel

private theorem tollW500k10h10 : WorstPoint.crestToll policyW500k10h10 10 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW500k10h10_1 : entry false policyW500k10h10 10 10 254000 239879 2 1999 0 500000 = true := by
  decide +kernel

private theorem partW500k10h10_2 : entry false policyW500k10h10 10 10 239879 235729 2 1964099 0 500000 = true := by
  decide +kernel

private theorem partW500k10h10_3 : entry false policyW500k10h10 10 10 235729 233975 2 1947079 0 500000 = true := by
  decide +kernel

private theorem partW500k10h10_5 : entry false policyW500k10h10 10 10 233975 215931 2 1939841 0 250000 = true := by
  decide +kernel

private theorem partW500k10h10_6 : entry false policyW500k10h10 10 10 215931 206914 2 1863737 0 250000 = true := by
  decide +kernel

private theorem partW500k10h10_7 : entry false policyW500k10h10 10 10 206914 203125 2 1824515 0 250000 = true := by
  decide +kernel

private theorem partW500k10h10_8 : entry false policyW500k10h10 10 10 203125 200424 2 1807777 0 250000 = true := by
  decide +kernel

private theorem partW500k10h10_10 : entry false policyW500k10h10 10 10 200424 188320 2 1795751 0 125000 = true := by
  decide +kernel

private theorem partW500k10h10_11 : entry false policyW500k10h10 10 10 188320 180655 2 1740837 0 125000 = true := by
  decide +kernel

private theorem partW500k10h10_12 : entry false policyW500k10h10 10 10 180655 173803 2 1705143 0 125000 = true := by
  decide +kernel

private theorem partW500k10h10_13 : entry false policyW500k10h10 10 10 173803 168525 2 1672589 0 125000 = true := by
  decide +kernel

private theorem partW500k10h10_14 : entry false policyW500k10h10 10 10 168525 164047 2 1647073 0 125000 = true := by
  decide +kernel

private theorem partW500k10h10_15 : entry false policyW500k10h10 10 10 164047 160941 2 1625111 0 125000 = true := by
  decide +kernel

private theorem partW500k10h10_16 : entry false policyW500k10h10 10 10 160941 158560 2 1609701 0 125000 = true := by
  decide +kernel

private theorem partW500k10h10_17 : entry false policyW500k10h10 10 10 158560 156453 2 1597785 0 125000 = true := by
  decide +kernel

private theorem partW500k10h10_19 : entry false policyW500k10h10 10 10 156453 144405 2 1587167 0 62500 = true := by
  decide +kernel

private theorem partW500k10h10_20 : entry false policyW500k10h10 10 10 144405 133637 2 1525029 0 62500 = true := by
  decide +kernel

private theorem partW500k10h10_21 : entry false policyW500k10h10 10 10 133637 123681 2 1467257 0 62500 = true := by
  decide +kernel

private theorem partW500k10h10_22 : entry false policyW500k10h10 10 10 123681 113099 2 1411735 0 62500 = true := by
  decide +kernel

private theorem partW500k10h10_23 : entry false policyW500k10h10 10 10 113099 100603 2 1350209 0 62500 = true := by
  decide +kernel

private theorem partW500k10h10_24 : entry false policyW500k10h10 10 10 100603 89408 2 1273721 0 62500 = true := by
  decide +kernel

private theorem partW500k10h10_25 : entry false policyW500k10h10 10 10 89408 80859 2 1201049 0 62500 = true := by
  decide +kernel

private theorem partW500k10h10_26 : entry false policyW500k10h10 10 10 80859 75051 2 1142431 0 62500 = true := by
  decide +kernel

private theorem partW500k10h10_27 : entry false policyW500k10h10 10 10 75051 71221 2 1100819 0 62500 = true := by
  decide +kernel

private theorem partW500k10h10_28 : entry false policyW500k10h10 10 10 71221 69173 2 1072493 0 62500 = true := by
  decide +kernel

private theorem partW500k10h10_30 : entry false policyW500k10h10 10 10 69173 65334 3 1057033 0 31250 = true := by
  decide +kernel

private theorem partW500k10h10_31 : entry false policyW500k10h10 10 10 65334 61188 3 1027423 0 31250 = true := by
  decide +kernel

private theorem partW500k10h10_32 : entry false policyW500k10h10 10 10 61188 56859 3 994451 0 31250 = true := by
  decide +kernel

private theorem partW500k10h10_33 : entry false policyW500k10h10 10 10 56859 51997 3 958807 0 31250 = true := by
  decide +kernel

private theorem partW500k10h10_34 : entry false policyW500k10h10 10 10 51997 46841 3 917117 0 31250 = true := by
  decide +kernel

private theorem partW500k10h10_35 : entry false policyW500k10h10 10 10 46841 41591 3 870713 0 31250 = true := by
  decide +kernel

private theorem partW500k10h10_36 : entry false policyW500k10h10 10 10 41591 36452 3 820757 0 31250 = true := by
  decide +kernel

private theorem partW500k10h10_37 : entry false policyW500k10h10 10 10 36452 31729 3 768699 0 31250 = true := by
  decide +kernel

private theorem partW500k10h10_38 : entry false policyW500k10h10 10 10 31729 27458 3 717507 0 31250 = true := by
  decide +kernel

private theorem partW500k10h10_39 : entry false policyW500k10h10 10 10 27458 23561 3 667821 0 31250 = true := by
  decide +kernel

private theorem partW500k10h10_40 : entry false policyW500k10h10 10 10 23561 20299 3 618985 0 31250 = true := by
  decide +kernel

private theorem partW500k10h10_41 : entry false policyW500k10h10 10 10 20299 17631 3 574901 0 31250 = true := by
  decide +kernel

private theorem partW500k10h10_42 : entry false policyW500k10h10 10 10 17631 15502 3 536129 0 31250 = true := by
  decide +kernel

private theorem partW500k10h10_43 : entry false policyW500k10h10 10 10 15502 13806 3 503031 0 31250 = true := by
  decide +kernel

private theorem partW500k10h10_44 : entry false policyW500k10h10 10 10 13806 12232 3 474997 0 31250 = true := by
  decide +kernel

private theorem partW500k10h10_45 : entry false policyW500k10h10 10 10 12232 10780 3 447395 0 31250 = true := by
  decide +kernel

private theorem partW500k10h10_47 : entry false policyW500k10h10 10 10 10780 8399 3 420309 0 10899 = true := by
  decide +kernel

private theorem partW500k10h10_48 : entry false policyW500k10h10 10 10 8399 6820 3 371587 0 10899 = true := by
  decide +kernel

private theorem partW500k10h10_50 : entry false policyW500k10h10 10 10 6820 5106 3 335335 0 5449 = true := by
  decide +kernel

private theorem partW500k10h10_51 : entry false policyW500k10h10 10 10 5106 3904 3 290827 0 5449 = true := by
  decide +kernel

private theorem partW500k10h10_52 : entry false policyW500k10h10 10 10 3904 3003 3 254929 0 5449 = true := by
  decide +kernel

private theorem partW500k10h10_53 : entry false policyW500k10h10 10 10 3003 0 2 224200 0 5449 = true := by
  decide +kernel

private theorem partW500k10h10_54 : entry false policyW500k10h10 10 10 6820 4620 3 272117 5449 10899 = true := by
  decide +kernel

private theorem partW500k10h10_55 : entry false policyW500k10h10 10 10 4620 0 2 190390 5449 10899 = true := by
  decide +kernel

private theorem chainW500k10h10_49 : ChainAt false policyW500k10h10 10 10 6820 0 10899 :=
  ChainAt.split (mid:=5449) (ChainAt.cons partW500k10h10_50 (ChainAt.cons partW500k10h10_51 (ChainAt.cons partW500k10h10_52 (ChainAt.endAt partW500k10h10_53)))) (ChainAt.cons partW500k10h10_54 (ChainAt.endAt partW500k10h10_55))

private theorem partW500k10h10_56 : entry false policyW500k10h10 10 10 10780 7519 3 319653 10899 31250 = true := by
  decide +kernel

private theorem partW500k10h10_57 : entry false policyW500k10h10 10 10 7519 4136 3 210067 10899 31250 = true := by
  decide +kernel

private theorem chainW500k10h10_58 : ChainAt false policyW500k10h10 10 10 4136 10899 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 4136) < 10899)

private theorem chainW500k10h10_46 : ChainAt false policyW500k10h10 10 10 10780 0 31250 :=
  ChainAt.split (mid:=10899) (ChainAt.cons partW500k10h10_47 (ChainAt.cons partW500k10h10_48 (chainW500k10h10_49))) (ChainAt.cons partW500k10h10_56 (ChainAt.cons partW500k10h10_57 (chainW500k10h10_58)))

private theorem chainW500k10h10_41 : ChainAt false policyW500k10h10 10 10 20299 0 31250 :=
  ChainAt.cons partW500k10h10_41 (ChainAt.cons partW500k10h10_42 (ChainAt.cons partW500k10h10_43 (ChainAt.cons partW500k10h10_44 (ChainAt.cons partW500k10h10_45 (chainW500k10h10_46)))))

private theorem partW500k10h10_59 : entry false policyW500k10h10 10 10 69173 62107 3 995227 31250 62500 = true := by
  decide +kernel

private theorem partW500k10h10_60 : entry false policyW500k10h10 10 10 62107 54334 3 932151 31250 62500 = true := by
  decide +kernel

private theorem partW500k10h10_61 : entry false policyW500k10h10 10 10 54334 46214 3 856965 31250 62500 = true := by
  decide +kernel

private theorem partW500k10h10_62 : entry false policyW500k10h10 10 10 46214 37998 3 769877 31250 62500 = true := by
  decide +kernel

private theorem partW500k10h10_63 : entry false policyW500k10h10 10 10 37998 30173 3 669061 31250 62500 = true := by
  decide +kernel

private theorem partW500k10h10_64 : entry false policyW500k10h10 10 10 30173 23001 3 553993 31250 62500 = true := by
  decide +kernel

private theorem partW500k10h10_65 : entry false policyW500k10h10 10 10 23001 14020 3 416675 31250 62500 = true := by
  decide +kernel

private theorem chainW500k10h10_66 : ChainAt false policyW500k10h10 10 10 14020 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 14020) < 31250)

private theorem chainW500k10h10_29 : ChainAt false policyW500k10h10 10 10 69173 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partW500k10h10_30 (ChainAt.cons partW500k10h10_31 (ChainAt.cons partW500k10h10_32 (ChainAt.cons partW500k10h10_33 (ChainAt.cons partW500k10h10_34 (ChainAt.cons partW500k10h10_35 (ChainAt.cons partW500k10h10_36 (ChainAt.cons partW500k10h10_37 (ChainAt.cons partW500k10h10_38 (ChainAt.cons partW500k10h10_39 (ChainAt.cons partW500k10h10_40 (chainW500k10h10_41)))))))))))) (ChainAt.cons partW500k10h10_59 (ChainAt.cons partW500k10h10_60 (ChainAt.cons partW500k10h10_61 (ChainAt.cons partW500k10h10_62 (ChainAt.cons partW500k10h10_63 (ChainAt.cons partW500k10h10_64 (ChainAt.cons partW500k10h10_65 (chainW500k10h10_66))))))))

private theorem chainW500k10h10_27 : ChainAt false policyW500k10h10 10 10 75051 0 62500 :=
  ChainAt.cons partW500k10h10_27 (ChainAt.cons partW500k10h10_28 (chainW500k10h10_29))

private theorem partW500k10h10_67 : entry false policyW500k10h10 10 10 156453 143354 2 1550873 62500 125000 = true := by
  decide +kernel

private theorem partW500k10h10_68 : entry false policyW500k10h10 10 10 143354 131946 2 1475101 62500 125000 = true := by
  decide +kernel

private theorem partW500k10h10_69 : entry false policyW500k10h10 10 10 131946 115968 2 1405447 62500 125000 = true := by
  decide +kernel

private theorem partW500k10h10_70 : entry false policyW500k10h10 10 10 115968 102237 2 1300947 62500 125000 = true := by
  decide +kernel

private theorem partW500k10h10_71 : entry false policyW500k10h10 10 10 102237 90459 2 1203043 62500 125000 = true := by
  decide +kernel

private theorem partW500k10h10_72 : entry false policyW500k10h10 10 10 90459 81560 2 1111311 62500 125000 = true := by
  decide +kernel

private theorem partW500k10h10_73 : entry false policyW500k10h10 10 10 81560 75777 2 1035863 62500 125000 = true := by
  decide +kernel

private theorem partW500k10h10_74 : entry false policyW500k10h10 10 10 75777 72074 2 983265 62500 125000 = true := by
  decide +kernel

private theorem partW500k10h10_75 : entry false policyW500k10h10 10 10 72074 68778 3 947809 62500 125000 = true := by
  decide +kernel

private theorem partW500k10h10_76 : entry false policyW500k10h10 10 10 68778 64583 3 914905 62500 125000 = true := by
  decide +kernel

private theorem partW500k10h10_77 : entry false policyW500k10h10 10 10 64583 59565 3 870915 62500 125000 = true := by
  decide +kernel

private theorem partW500k10h10_78 : entry false policyW500k10h10 10 10 59565 54391 3 814593 62500 125000 = true := by
  decide +kernel

private theorem partW500k10h10_79 : entry false policyW500k10h10 10 10 54391 47603 3 751195 62500 125000 = true := by
  decide +kernel

private theorem partW500k10h10_80 : entry false policyW500k10h10 10 10 47603 38620 3 656569 62500 125000 = true := by
  decide +kernel

private theorem partW500k10h10_81 : entry false policyW500k10h10 10 10 38620 25993 3 495441 62500 125000 = true := by
  decide +kernel

private theorem chainW500k10h10_82 : ChainAt false policyW500k10h10 10 10 25993 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 25993) < 62500)

private theorem chainW500k10h10_75 : ChainAt false policyW500k10h10 10 10 72074 62500 125000 :=
  ChainAt.cons partW500k10h10_75 (ChainAt.cons partW500k10h10_76 (ChainAt.cons partW500k10h10_77 (ChainAt.cons partW500k10h10_78 (ChainAt.cons partW500k10h10_79 (ChainAt.cons partW500k10h10_80 (ChainAt.cons partW500k10h10_81 (chainW500k10h10_82)))))))

private theorem chainW500k10h10_18 : ChainAt false policyW500k10h10 10 10 156453 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partW500k10h10_19 (ChainAt.cons partW500k10h10_20 (ChainAt.cons partW500k10h10_21 (ChainAt.cons partW500k10h10_22 (ChainAt.cons partW500k10h10_23 (ChainAt.cons partW500k10h10_24 (ChainAt.cons partW500k10h10_25 (ChainAt.cons partW500k10h10_26 (chainW500k10h10_27))))))))) (ChainAt.cons partW500k10h10_67 (ChainAt.cons partW500k10h10_68 (ChainAt.cons partW500k10h10_69 (ChainAt.cons partW500k10h10_70 (ChainAt.cons partW500k10h10_71 (ChainAt.cons partW500k10h10_72 (ChainAt.cons partW500k10h10_73 (ChainAt.cons partW500k10h10_74 (chainW500k10h10_75)))))))))

private theorem chainW500k10h10_13 : ChainAt false policyW500k10h10 10 10 173803 0 125000 :=
  ChainAt.cons partW500k10h10_13 (ChainAt.cons partW500k10h10_14 (ChainAt.cons partW500k10h10_15 (ChainAt.cons partW500k10h10_16 (ChainAt.cons partW500k10h10_17 (chainW500k10h10_18)))))

private theorem partW500k10h10_83 : entry false policyW500k10h10 10 10 200424 187952 2 1761417 125000 250000 = true := by
  decide +kernel

private theorem partW500k10h10_84 : entry false policyW500k10h10 10 10 187952 180022 2 1693659 125000 250000 = true := by
  decide +kernel

private theorem partW500k10h10_85 : entry false policyW500k10h10 10 10 180022 172885 2 1648865 125000 250000 = true := by
  decide +kernel

private theorem partW500k10h10_86 : entry false policyW500k10h10 10 10 172885 167257 2 1607281 125000 250000 = true := by
  decide +kernel

private theorem partW500k10h10_87 : entry false policyW500k10h10 10 10 167257 162743 2 1573567 125000 250000 = true := by
  decide +kernel

private theorem partW500k10h10_88 : entry false policyW500k10h10 10 10 162743 158541 2 1545889 125000 250000 = true := by
  decide +kernel

private theorem partW500k10h10_89 : entry false policyW500k10h10 10 10 158541 154402 2 1519579 125000 250000 = true := by
  decide +kernel

private theorem partW500k10h10_90 : entry false policyW500k10h10 10 10 154402 151244 2 1493119 125000 250000 = true := by
  decide +kernel

private theorem partW500k10h10_91 : entry false policyW500k10h10 10 10 151244 143245 2 1472543 125000 250000 = true := by
  decide +kernel

private theorem partW500k10h10_92 : entry false policyW500k10h10 10 10 143245 132039 2 1418797 125000 250000 = true := by
  decide +kernel

private theorem partW500k10h10_93 : entry false policyW500k10h10 10 10 132039 120426 2 1339033 125000 250000 = true := by
  decide +kernel

private theorem partW500k10h10_94 : entry false policyW500k10h10 10 10 120426 110186 2 1249645 125000 250000 = true := by
  decide +kernel

private theorem partW500k10h10_95 : entry false policyW500k10h10 10 10 110186 100946 2 1163559 125000 250000 = true := by
  decide +kernel

private theorem partW500k10h10_96 : entry false policyW500k10h10 10 10 100946 91778 2 1078189 125000 250000 = true := by
  decide +kernel

private theorem partW500k10h10_97 : entry false policyW500k10h10 10 10 91778 83314 2 983663 125000 250000 = true := by
  decide +kernel

private theorem partW500k10h10_98 : entry false policyW500k10h10 10 10 83314 75623 2 883909 125000 250000 = true := by
  decide +kernel

private theorem partW500k10h10_99 : entry false policyW500k10h10 10 10 75623 63079 3 776987 125000 250000 = true := by
  decide +kernel

private theorem partW500k10h10_100 : entry false policyW500k10h10 10 10 63079 41207 3 522891 125000 250000 = true := by
  decide +kernel

private theorem chainW500k10h10_101 : ChainAt false policyW500k10h10 10 10 41207 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 41207) < 125000)

private theorem chainW500k10h10_100 : ChainAt false policyW500k10h10 10 10 63079 125000 250000 :=
  ChainAt.cons partW500k10h10_100 (chainW500k10h10_101)

private theorem chainW500k10h10_86 : ChainAt false policyW500k10h10 10 10 172885 125000 250000 :=
  ChainAt.cons partW500k10h10_86 (ChainAt.cons partW500k10h10_87 (ChainAt.cons partW500k10h10_88 (ChainAt.cons partW500k10h10_89 (ChainAt.cons partW500k10h10_90 (ChainAt.cons partW500k10h10_91 (ChainAt.cons partW500k10h10_92 (ChainAt.cons partW500k10h10_93 (ChainAt.cons partW500k10h10_94 (ChainAt.cons partW500k10h10_95 (ChainAt.cons partW500k10h10_96 (ChainAt.cons partW500k10h10_97 (ChainAt.cons partW500k10h10_98 (ChainAt.cons partW500k10h10_99 (chainW500k10h10_100))))))))))))))

private theorem chainW500k10h10_9 : ChainAt false policyW500k10h10 10 10 200424 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partW500k10h10_10 (ChainAt.cons partW500k10h10_11 (ChainAt.cons partW500k10h10_12 (chainW500k10h10_13)))) (ChainAt.cons partW500k10h10_83 (ChainAt.cons partW500k10h10_84 (ChainAt.cons partW500k10h10_85 (chainW500k10h10_86))))

private theorem partW500k10h10_102 : entry false policyW500k10h10 10 10 233975 203455 2 1916951 250000 500000 = true := by
  decide +kernel

private theorem partW500k10h10_103 : entry false policyW500k10h10 10 10 203455 196031 2 1731901 250000 500000 = true := by
  decide +kernel

private theorem partW500k10h10_104 : entry false policyW500k10h10 10 10 196031 192829 2 1682497 250000 500000 = true := by
  decide +kernel

private theorem partW500k10h10_105 : entry false policyW500k10h10 10 10 192829 190661 2 1660539 250000 500000 = true := by
  decide +kernel

private theorem partW500k10h10_107 : entry false policyW500k10h10 10 10 190661 178561 2 1645429 250000 375000 = true := by
  decide +kernel

private theorem partW500k10h10_108 : entry false policyW500k10h10 10 10 178561 165017 2 1557131 250000 375000 = true := by
  decide +kernel

private theorem partW500k10h10_109 : entry false policyW500k10h10 10 10 165017 148042 2 1448545 250000 375000 = true := by
  decide +kernel

private theorem partW500k10h10_110 : entry false policyW500k10h10 10 10 148042 127121 2 1291559 250000 375000 = true := by
  decide +kernel

private theorem partW500k10h10_111 : entry false policyW500k10h10 10 10 127121 101557 2 1037859 250000 375000 = true := by
  decide +kernel

private theorem chainW500k10h10_112 : ChainAt false policyW500k10h10 10 10 101557 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 101557) < 250000)

private theorem chainW500k10h10_110 : ChainAt false policyW500k10h10 10 10 148042 250000 375000 :=
  ChainAt.cons partW500k10h10_110 (ChainAt.cons partW500k10h10_111 (chainW500k10h10_112))

private theorem partW500k10h10_113 : entry false policyW500k10h10 10 10 190661 166528 2 1537993 375000 500000 = true := by
  decide +kernel

private theorem partW500k10h10_114 : entry false policyW500k10h10 10 10 166528 129144 2 1231393 375000 500000 = true := by
  decide +kernel

private theorem chainW500k10h10_115 : ChainAt false policyW500k10h10 10 10 129144 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 129144) < 375000)

private theorem chainW500k10h10_106 : ChainAt false policyW500k10h10 10 10 190661 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partW500k10h10_107 (ChainAt.cons partW500k10h10_108 (ChainAt.cons partW500k10h10_109 (chainW500k10h10_110)))) (ChainAt.cons partW500k10h10_113 (ChainAt.cons partW500k10h10_114 (chainW500k10h10_115)))

private theorem chainW500k10h10_4 : ChainAt false policyW500k10h10 10 10 233975 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partW500k10h10_5 (ChainAt.cons partW500k10h10_6 (ChainAt.cons partW500k10h10_7 (ChainAt.cons partW500k10h10_8 (chainW500k10h10_9))))) (ChainAt.cons partW500k10h10_102 (ChainAt.cons partW500k10h10_103 (ChainAt.cons partW500k10h10_104 (ChainAt.cons partW500k10h10_105 (chainW500k10h10_106)))))

private theorem partW500k10h10_116 : entry false policyW500k10h10 10 10 254000 213450 2 1999 500000 1000000 = true := by
  decide +kernel

private theorem partW500k10h10_117 : entry false policyW500k10h10 10 10 213450 172482 2 1649363 500000 1000000 = true := by
  decide +kernel

private theorem chainW500k10h10_118 : ChainAt false policyW500k10h10 10 10 172482 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 172482) < 500000)

private theorem chainW500k10h10_0 : ChainAt false policyW500k10h10 10 10 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partW500k10h10_1 (ChainAt.cons partW500k10h10_2 (ChainAt.cons partW500k10h10_3 (chainW500k10h10_4)))) (ChainAt.cons partW500k10h10_116 (ChainAt.cons partW500k10h10_117 (chainW500k10h10_118)))

private theorem coverW500k10h10 : Covers false policyW500k10h10 10 10 :=
  chainW500k10h10_0

theorem rangeW500k10h10 : Section false 500 574 10 10 :=
  section_of (N:=500) (M:=574) (k:=10) (H:=10) (p:=8655) (u:=91474) (P:=17770) coverW500k10h10 tollW500k10h10 gainW500k10h10
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
