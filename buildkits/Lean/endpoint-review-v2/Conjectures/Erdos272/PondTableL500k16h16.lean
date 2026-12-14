module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 500 to 518, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL500k16h16 : Mid.Policy := ⟨500, 518, 37, 16, 11359, 102759, false⟩

private theorem gainL500k16h16 : WorstPoint.Gram.checkGain true 15 36175 500 19 = true := by
  decide +kernel

private theorem tollL500k16h16 : WorstPoint.crestToll policyL500k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL500k16h16_1 : entry false policyL500k16h16 16 16 254000 238667 4 1999 0 500000 = true := by
  decide +kernel

private theorem partL500k16h16_2 : entry false policyL500k16h16 16 16 238667 234483 4 1959145 0 500000 = true := by
  decide +kernel

private theorem partL500k16h16_3 : entry false policyL500k16h16 16 16 234483 232654 4 1941939 0 500000 = true := by
  decide +kernel

private theorem partL500k16h16_4 : entry false policyL500k16h16 16 16 232654 228737 4 1934371 0 500000 = true := by
  decide +kernel

private theorem partL500k16h16_5 : entry false policyL500k16h16 16 16 228737 226915 4 1918061 0 500000 = true := by
  decide +kernel

private theorem partL500k16h16_7 : entry false policyL500k16h16 16 16 226915 211744 4 1910425 0 250000 = true := by
  decide +kernel

private theorem partL500k16h16_8 : entry false policyL500k16h16 16 16 211744 204266 4 1845627 0 250000 = true := by
  decide +kernel

private theorem partL500k16h16_9 : entry false policyL500k16h16 16 16 204266 200838 4 1812833 0 250000 = true := by
  decide +kernel

private theorem partL500k16h16_10 : entry false policyL500k16h16 16 16 200838 197215 4 1797601 0 250000 = true := by
  decide +kernel

private theorem partL500k16h16_11 : entry false policyL500k16h16 16 16 197215 195482 4 1781357 0 250000 = true := by
  decide +kernel

private theorem partL500k16h16_13 : entry false policyL500k16h16 16 16 195482 182896 4 1773535 0 125000 = true := by
  decide +kernel

private theorem partL500k16h16_14 : entry false policyL500k16h16 16 16 182896 173953 4 1715655 0 125000 = true := by
  decide +kernel

private theorem partL500k16h16_15 : entry false policyL500k16h16 16 16 173953 166459 4 1673309 0 125000 = true := by
  decide +kernel

private theorem partL500k16h16_16 : entry false policyL500k16h16 16 16 166459 160699 4 1636977 0 125000 = true := by
  decide +kernel

private theorem partL500k16h16_17 : entry false policyL500k16h16 16 16 160699 156167 4 1608493 0 125000 = true := by
  decide +kernel

private theorem partL500k16h16_18 : entry false policyL500k16h16 16 16 156167 153104 4 1585721 0 125000 = true := by
  decide +kernel

private theorem partL500k16h16_19 : entry false policyL500k16h16 16 16 153104 150594 4 1570143 0 125000 = true := by
  decide +kernel

private theorem partL500k16h16_20 : entry false policyL500k16h16 16 16 150594 148603 4 1557259 0 125000 = true := by
  decide +kernel

private theorem partL500k16h16_21 : entry false policyL500k16h16 16 16 148603 146671 4 1546965 0 125000 = true := by
  decide +kernel

private theorem partL500k16h16_23 : entry false policyL500k16h16 16 16 146671 135815 4 1536909 0 62500 = true := by
  decide +kernel

private theorem partL500k16h16_24 : entry false policyL500k16h16 16 16 135815 127418 4 1479125 0 62500 = true := by
  decide +kernel

private theorem partL500k16h16_25 : entry false policyL500k16h16 16 16 127418 121563 4 1432829 0 62500 = true := by
  decide +kernel

private theorem partL500k16h16_26 : entry false policyL500k16h16 16 16 121563 114398 4 1399637 0 62500 = true := by
  decide +kernel

private theorem partL500k16h16_27 : entry false policyL500k16h16 16 16 114398 108039 4 1357913 0 62500 = true := by
  decide +kernel

private theorem partL500k16h16_28 : entry false policyL500k16h16 16 16 108039 103373 5 1319773 0 62500 = true := by
  decide +kernel

private theorem partL500k16h16_29 : entry false policyL500k16h16 16 16 103373 99688 5 1291069 0 62500 = true := by
  decide +kernel

private theorem partL500k16h16_30 : entry false policyL500k16h16 16 16 99688 96304 5 1267939 0 62500 = true := by
  decide +kernel

private theorem partL500k16h16_31 : entry false policyL500k16h16 16 16 96304 93619 5 1246317 0 62500 = true := by
  decide +kernel

private theorem partL500k16h16_32 : entry false policyL500k16h16 16 16 93619 90696 5 1228891 0 62500 = true := by
  decide +kernel

private theorem partL500k16h16_33 : entry false policyL500k16h16 16 16 90696 88787 5 1209633 0 62500 = true := by
  decide +kernel

private theorem partL500k16h16_34 : entry false policyL500k16h16 16 16 88787 86666 5 1196887 0 62500 = true := by
  decide +kernel

private theorem partL500k16h16_35 : entry false policyL500k16h16 16 16 86666 85105 5 1182565 0 62500 = true := by
  decide +kernel

private theorem partL500k16h16_37 : entry false policyL500k16h16 16 16 85105 81522 5 1171913 0 31250 = true := by
  decide +kernel

private theorem partL500k16h16_38 : entry false policyL500k16h16 16 16 81522 78768 5 1147085 0 31250 = true := by
  decide +kernel

private theorem partL500k16h16_39 : entry false policyL500k16h16 16 16 78768 76564 5 1127627 0 31250 = true := by
  decide +kernel

private theorem partL500k16h16_40 : entry false policyL500k16h16 16 16 76564 74921 5 1111811 0 31250 = true := by
  decide +kernel

private theorem partL500k16h16_42 : entry false policyL500k16h16 16 16 74921 70655 4 742223842092 0 15625 = true := by
  decide +kernel

private theorem partL500k16h16_43 : entry false policyL500k16h16 16 16 70655 64067 4 760039828280 0 15625 = true := by
  decide +kernel

private theorem partL500k16h16_44 : entry false policyL500k16h16 16 16 64067 53977 4 787885805344 0 15625 = true := by
  decide +kernel

private theorem partL500k16h16_45 : entry false policyL500k16h16 16 16 53977 38530 4 831353765672 0 15625 = true := by
  decide +kernel

private theorem partL500k16h16_46 : entry false policyL500k16h16 16 16 38530 14671 4 899967690130 0 15625 = true := by
  decide +kernel

private theorem partL500k16h16_47 : entry false policyL500k16h16 16 16 14671 0 2 489496 0 15625 = true := by
  decide +kernel

private theorem partL500k16h16_48 : entry false policyL500k16h16 16 16 74921 72048 4 682739755672 15625 31250 = true := by
  decide +kernel

private theorem partL500k16h16_49 : entry false policyL500k16h16 16 16 72048 67587 4 694609745130 15625 31250 = true := by
  decide +kernel

private theorem partL500k16h16_50 : entry false policyL500k16h16 16 16 67587 60873 4 713187727890 15625 31250 = true := by
  decide +kernel

private theorem partL500k16h16_51 : entry false policyL500k16h16 16 16 60873 50819 4 741491699666 15625 31250 = true := by
  decide +kernel

private theorem partL500k16h16_52 : entry false policyL500k16h16 16 16 50819 35638 4 784689651048 15625 31250 = true := by
  decide +kernel

private theorem partL500k16h16_53 : entry false policyL500k16h16 16 16 35638 12458 4 851909556130 15625 31250 = true := by
  decide +kernel

private theorem partL500k16h16_54 : entry false policyL500k16h16 16 16 12458 0 2 310668 15625 31250 = true := by
  decide +kernel

private theorem chainL500k16h16_41 : ChainAt false policyL500k16h16 16 16 74921 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partL500k16h16_42 (ChainAt.cons partL500k16h16_43 (ChainAt.cons partL500k16h16_44 (ChainAt.cons partL500k16h16_45 (ChainAt.cons partL500k16h16_46 (ChainAt.endAt partL500k16h16_47)))))) (ChainAt.cons partL500k16h16_48 (ChainAt.cons partL500k16h16_49 (ChainAt.cons partL500k16h16_50 (ChainAt.cons partL500k16h16_51 (ChainAt.cons partL500k16h16_52 (ChainAt.cons partL500k16h16_53 (ChainAt.endAt partL500k16h16_54)))))))

private theorem partL500k16h16_55 : entry false policyL500k16h16 16 16 85105 79553 5 1123715 31250 62500 = true := by
  decide +kernel

private theorem partL500k16h16_56 : entry false policyL500k16h16 16 16 79553 75480 5 1080791 31250 62500 = true := by
  decide +kernel

private theorem partL500k16h16_57 : entry false policyL500k16h16 16 16 75480 72432 5 1048107 31250 62500 = true := by
  decide +kernel

private theorem partL500k16h16_58 : entry false policyL500k16h16 16 16 72432 70110 5 1022917 31250 62500 = true := by
  decide +kernel

private theorem partL500k16h16_59 : entry false policyL500k16h16 16 16 70110 68546 5 1003273 31250 62500 = true := by
  decide +kernel

private theorem partL500k16h16_61 : entry false policyL500k16h16 16 16 68546 62845 4 649893639696 31250 46875 = true := by
  decide +kernel

private theorem partL500k16h16_62 : entry false policyL500k16h16 16 16 62845 54335 4 673627612578 31250 46875 = true := by
  decide +kernel

private theorem partL500k16h16_63 : entry false policyL500k16h16 16 16 54335 41680 4 709615566588 31250 46875 = true := by
  decide +kernel

private theorem partL500k16h16_64 : entry false policyL500k16h16 16 16 41680 22509 4 764449480630 31250 46875 = true := by
  decide +kernel

private theorem partL500k16h16_65 : entry false policyL500k16h16 16 16 22509 0 3 405214 31250 46875 = true := by
  decide +kernel

private theorem partL500k16h16_66 : entry false policyL500k16h16 16 16 68546 64001 5 545001498458 46875 62500 = true := by
  decide +kernel

private theorem partL500k16h16_67 : entry false policyL500k16h16 16 16 64001 57307 5 563295473096 46875 62500 = true := by
  decide +kernel

private theorem partL500k16h16_68 : entry false policyL500k16h16 16 16 57307 47513 5 590551431394 46875 62500 = true := by
  decide +kernel

private theorem partL500k16h16_69 : entry false policyL500k16h16 16 16 47513 32960 4 679303405744 46875 62500 = true := by
  decide +kernel

private theorem partL500k16h16_70 : entry false policyL500k16h16 16 16 32960 9600 4 500184 46875 62500 = true := by
  decide +kernel

private theorem chainL500k16h16_71 : ChainAt false policyL500k16h16 16 16 9600 46875 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 9600) < 46875)

private theorem chainL500k16h16_60 : ChainAt false policyL500k16h16 16 16 68546 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons partL500k16h16_61 (ChainAt.cons partL500k16h16_62 (ChainAt.cons partL500k16h16_63 (ChainAt.cons partL500k16h16_64 (ChainAt.endAt partL500k16h16_65))))) (ChainAt.cons partL500k16h16_66 (ChainAt.cons partL500k16h16_67 (ChainAt.cons partL500k16h16_68 (ChainAt.cons partL500k16h16_69 (ChainAt.cons partL500k16h16_70 (chainL500k16h16_71))))))

private theorem chainL500k16h16_59 : ChainAt false policyL500k16h16 16 16 70110 31250 62500 :=
  ChainAt.cons partL500k16h16_59 (chainL500k16h16_60)

private theorem chainL500k16h16_36 : ChainAt false policyL500k16h16 16 16 85105 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL500k16h16_37 (ChainAt.cons partL500k16h16_38 (ChainAt.cons partL500k16h16_39 (ChainAt.cons partL500k16h16_40 (chainL500k16h16_41))))) (ChainAt.cons partL500k16h16_55 (ChainAt.cons partL500k16h16_56 (ChainAt.cons partL500k16h16_57 (ChainAt.cons partL500k16h16_58 (chainL500k16h16_59)))))

private theorem chainL500k16h16_27 : ChainAt false policyL500k16h16 16 16 114398 0 62500 :=
  ChainAt.cons partL500k16h16_27 (ChainAt.cons partL500k16h16_28 (ChainAt.cons partL500k16h16_29 (ChainAt.cons partL500k16h16_30 (ChainAt.cons partL500k16h16_31 (ChainAt.cons partL500k16h16_32 (ChainAt.cons partL500k16h16_33 (ChainAt.cons partL500k16h16_34 (ChainAt.cons partL500k16h16_35 (chainL500k16h16_36)))))))))

private theorem partL500k16h16_72 : entry false policyL500k16h16 16 16 146671 132806 4 1494685 62500 125000 = true := by
  decide +kernel

private theorem partL500k16h16_73 : entry false policyL500k16h16 16 16 132806 118657 4 1410831 62500 125000 = true := by
  decide +kernel

private theorem partL500k16h16_74 : entry false policyL500k16h16 16 16 118657 108334 4 1319177 62500 125000 = true := by
  decide +kernel

private theorem partL500k16h16_75 : entry false policyL500k16h16 16 16 108334 101402 4 1247575 62500 125000 = true := by
  decide +kernel

private theorem partL500k16h16_76 : entry false policyL500k16h16 16 16 101402 95021 5 1196799 62500 125000 = true := by
  decide +kernel

private theorem partL500k16h16_77 : entry false policyL500k16h16 16 16 95021 89655 5 1147823 62500 125000 = true := by
  decide +kernel

private theorem partL500k16h16_78 : entry false policyL500k16h16 16 16 89655 85079 5 1104735 62500 125000 = true := by
  decide +kernel

private theorem partL500k16h16_79 : entry false policyL500k16h16 16 16 85079 81397 5 1066425 62500 125000 = true := by
  decide +kernel

private theorem partL500k16h16_80 : entry false policyL500k16h16 16 16 81397 78289 5 1034423 62500 125000 = true := by
  decide +kernel

private theorem partL500k16h16_81 : entry false policyL500k16h16 16 16 78289 76253 5 1006501 62500 125000 = true := by
  decide +kernel

private theorem partL500k16h16_82 : entry false policyL500k16h16 16 16 76253 74765 5 987715 62500 125000 = true := by
  decide +kernel

private theorem partL500k16h16_84 : entry false policyL500k16h16 16 16 74765 70176 5 973723 62500 93750 = true := by
  decide +kernel

private theorem partL500k16h16_85 : entry false policyL500k16h16 16 16 70176 66858 5 929027 62500 93750 = true := by
  decide +kernel

private theorem partL500k16h16_86 : entry false policyL500k16h16 16 16 66858 64511 5 895085 62500 93750 = true := by
  decide +kernel

private theorem partL500k16h16_87 : entry false policyL500k16h16 16 16 64511 62816 5 870137 62500 93750 = true := by
  decide +kernel

private theorem partL500k16h16_88 : entry false policyL500k16h16 16 16 62816 60917 5 509865361448 62500 93750 = true := by
  decide +kernel

private theorem partL500k16h16_89 : entry false policyL500k16h16 16 16 60917 58146 5 517513347726 62500 93750 = true := by
  decide +kernel

private theorem partL500k16h16_90 : entry false policyL500k16h16 16 16 58146 54189 5 528727326530 62500 93750 = true := by
  decide +kernel

private theorem partL500k16h16_91 : entry false policyL500k16h16 16 16 54189 48523 5 748588 62500 93750 = true := by
  decide +kernel

private theorem partL500k16h16_92 : entry false policyL500k16h16 16 16 48523 38953 5 670364 62500 93750 = true := by
  decide +kernel

private theorem partL500k16h16_93 : entry false policyL500k16h16 16 16 38953 20436 4 502658 62500 93750 = true := by
  decide +kernel

private theorem chainL500k16h16_94 : ChainAt false policyL500k16h16 16 16 20436 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 20436) < 62500)

private theorem chainL500k16h16_90 : ChainAt false policyL500k16h16 16 16 58146 62500 93750 :=
  ChainAt.cons partL500k16h16_90 (ChainAt.cons partL500k16h16_91 (ChainAt.cons partL500k16h16_92 (ChainAt.cons partL500k16h16_93 (chainL500k16h16_94))))

private theorem partL500k16h16_95 : entry false policyL500k16h16 16 16 74765 68881 5 886329 93750 125000 = true := by
  decide +kernel

private theorem partL500k16h16_96 : entry false policyL500k16h16 16 16 68881 64097 5 814797 93750 125000 = true := by
  decide +kernel

private theorem partL500k16h16_97 : entry false policyL500k16h16 16 16 64097 60431 5 749915 93750 125000 = true := by
  decide +kernel

private theorem partL500k16h16_98 : entry false policyL500k16h16 16 16 60431 57596 5 694551 93750 125000 = true := by
  decide +kernel

private theorem partL500k16h16_99 : entry false policyL500k16h16 16 16 57596 52614 5 647136 93750 125000 = true := by
  decide +kernel

private theorem partL500k16h16_100 : entry false policyL500k16h16 16 16 52614 42435 5 548844 93750 125000 = true := by
  decide +kernel

private theorem chainL500k16h16_101 : ChainAt false policyL500k16h16 16 16 42435 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 42435) < 93750)

private theorem chainL500k16h16_83 : ChainAt false policyL500k16h16 16 16 74765 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partL500k16h16_84 (ChainAt.cons partL500k16h16_85 (ChainAt.cons partL500k16h16_86 (ChainAt.cons partL500k16h16_87 (ChainAt.cons partL500k16h16_88 (ChainAt.cons partL500k16h16_89 (chainL500k16h16_90))))))) (ChainAt.cons partL500k16h16_95 (ChainAt.cons partL500k16h16_96 (ChainAt.cons partL500k16h16_97 (ChainAt.cons partL500k16h16_98 (ChainAt.cons partL500k16h16_99 (ChainAt.cons partL500k16h16_100 (chainL500k16h16_101)))))))

private theorem chainL500k16h16_76 : ChainAt false policyL500k16h16 16 16 101402 62500 125000 :=
  ChainAt.cons partL500k16h16_76 (ChainAt.cons partL500k16h16_77 (ChainAt.cons partL500k16h16_78 (ChainAt.cons partL500k16h16_79 (ChainAt.cons partL500k16h16_80 (ChainAt.cons partL500k16h16_81 (ChainAt.cons partL500k16h16_82 (chainL500k16h16_83)))))))

private theorem chainL500k16h16_22 : ChainAt false policyL500k16h16 16 16 146671 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL500k16h16_23 (ChainAt.cons partL500k16h16_24 (ChainAt.cons partL500k16h16_25 (ChainAt.cons partL500k16h16_26 (chainL500k16h16_27))))) (ChainAt.cons partL500k16h16_72 (ChainAt.cons partL500k16h16_73 (ChainAt.cons partL500k16h16_74 (ChainAt.cons partL500k16h16_75 (chainL500k16h16_76)))))

private theorem chainL500k16h16_13 : ChainAt false policyL500k16h16 16 16 195482 0 125000 :=
  ChainAt.cons partL500k16h16_13 (ChainAt.cons partL500k16h16_14 (ChainAt.cons partL500k16h16_15 (ChainAt.cons partL500k16h16_16 (ChainAt.cons partL500k16h16_17 (ChainAt.cons partL500k16h16_18 (ChainAt.cons partL500k16h16_19 (ChainAt.cons partL500k16h16_20 (ChainAt.cons partL500k16h16_21 (chainL500k16h16_22)))))))))

private theorem partL500k16h16_102 : entry false policyL500k16h16 16 16 195482 178104 4 1734939 125000 250000 = true := by
  decide +kernel

private theorem partL500k16h16_103 : entry false policyL500k16h16 16 16 178104 164217 4 1637813 125000 250000 = true := by
  decide +kernel

private theorem partL500k16h16_104 : entry false policyL500k16h16 16 16 164217 153817 4 1554991 125000 250000 = true := by
  decide +kernel

private theorem partL500k16h16_105 : entry false policyL500k16h16 16 16 153817 143714 4 1489333 125000 250000 = true := by
  decide +kernel

private theorem partL500k16h16_106 : entry false policyL500k16h16 16 16 143714 130829 4 1422017 125000 250000 = true := by
  decide +kernel

private theorem partL500k16h16_107 : entry false policyL500k16h16 16 16 130829 121087 4 1330067 125000 250000 = true := by
  decide +kernel

private theorem partL500k16h16_108 : entry false policyL500k16h16 16 16 121087 113748 4 1254947 125000 250000 = true := by
  decide +kernel

private theorem partL500k16h16_109 : entry false policyL500k16h16 16 16 113748 108325 4 1194399 125000 250000 = true := by
  decide +kernel

private theorem partL500k16h16_110 : entry false policyL500k16h16 16 16 108325 104559 4 1147023 125000 250000 = true := by
  decide +kernel

private theorem partL500k16h16_111 : entry false policyL500k16h16 16 16 104559 101176 4 1112583 125000 250000 = true := by
  decide +kernel

private theorem partL500k16h16_112 : entry false policyL500k16h16 16 16 101176 97129 5 1080421 125000 250000 = true := by
  decide +kernel

private theorem partL500k16h16_113 : entry false policyL500k16h16 16 16 97129 92664 5 1040217 125000 250000 = true := by
  decide +kernel

private theorem partL500k16h16_114 : entry false policyL500k16h16 16 16 92664 87156 5 993327 125000 250000 = true := by
  decide +kernel

private theorem partL500k16h16_115 : entry false policyL500k16h16 16 16 87156 81293 5 931017 125000 250000 = true := by
  decide +kernel

private theorem partL500k16h16_116 : entry false policyL500k16h16 16 16 81293 74711 5 857653 125000 250000 = true := by
  decide +kernel

private theorem partL500k16h16_117 : entry false policyL500k16h16 16 16 74711 67760 5 762817 125000 250000 = true := by
  decide +kernel

private theorem partL500k16h16_118 : entry false policyL500k16h16 16 16 67760 59204 5 637965 125000 250000 = true := by
  decide +kernel

private theorem partL500k16h16_119 : entry false policyL500k16h16 16 16 59204 45410 5 295052648866 125000 250000 = true := by
  decide +kernel

private theorem chainL500k16h16_120 : ChainAt false policyL500k16h16 16 16 45410 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 45410) < 125000)

private theorem chainL500k16h16_116 : ChainAt false policyL500k16h16 16 16 81293 125000 250000 :=
  ChainAt.cons partL500k16h16_116 (ChainAt.cons partL500k16h16_117 (ChainAt.cons partL500k16h16_118 (ChainAt.cons partL500k16h16_119 (chainL500k16h16_120))))

private theorem chainL500k16h16_102 : ChainAt false policyL500k16h16 16 16 195482 125000 250000 :=
  ChainAt.cons partL500k16h16_102 (ChainAt.cons partL500k16h16_103 (ChainAt.cons partL500k16h16_104 (ChainAt.cons partL500k16h16_105 (ChainAt.cons partL500k16h16_106 (ChainAt.cons partL500k16h16_107 (ChainAt.cons partL500k16h16_108 (ChainAt.cons partL500k16h16_109 (ChainAt.cons partL500k16h16_110 (ChainAt.cons partL500k16h16_111 (ChainAt.cons partL500k16h16_112 (ChainAt.cons partL500k16h16_113 (ChainAt.cons partL500k16h16_114 (ChainAt.cons partL500k16h16_115 (chainL500k16h16_116))))))))))))))

private theorem chainL500k16h16_12 : ChainAt false policyL500k16h16 16 16 195482 0 250000 :=
  ChainAt.split (mid:=125000) (chainL500k16h16_13) (chainL500k16h16_102)

private theorem partL500k16h16_121 : entry false policyL500k16h16 16 16 226915 199710 4 1876367 250000 500000 = true := by
  decide +kernel

private theorem partL500k16h16_122 : entry false policyL500k16h16 16 16 199710 185298 4 1707233 250000 500000 = true := by
  decide +kernel

private theorem partL500k16h16_123 : entry false policyL500k16h16 16 16 185298 177406 4 1607167 250000 500000 = true := by
  decide +kernel

private theorem partL500k16h16_124 : entry false policyL500k16h16 16 16 177406 161821 4 1548313 250000 500000 = true := by
  decide +kernel

private theorem partL500k16h16_125 : entry false policyL500k16h16 16 16 161821 141320 4 1421045 250000 500000 = true := by
  decide +kernel

private theorem partL500k16h16_126 : entry false policyL500k16h16 16 16 141320 120593 4 1219929 250000 500000 = true := by
  decide +kernel

private theorem partL500k16h16_127 : entry false policyL500k16h16 16 16 120593 97525 5 928663 250000 500000 = true := by
  decide +kernel

private theorem chainL500k16h16_128 : ChainAt false policyL500k16h16 16 16 97525 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 97525) < 250000)

private theorem chainL500k16h16_127 : ChainAt false policyL500k16h16 16 16 120593 250000 500000 :=
  ChainAt.cons partL500k16h16_127 (chainL500k16h16_128)

private theorem chainL500k16h16_6 : ChainAt false policyL500k16h16 16 16 226915 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL500k16h16_7 (ChainAt.cons partL500k16h16_8 (ChainAt.cons partL500k16h16_9 (ChainAt.cons partL500k16h16_10 (ChainAt.cons partL500k16h16_11 (chainL500k16h16_12)))))) (ChainAt.cons partL500k16h16_121 (ChainAt.cons partL500k16h16_122 (ChainAt.cons partL500k16h16_123 (ChainAt.cons partL500k16h16_124 (ChainAt.cons partL500k16h16_125 (ChainAt.cons partL500k16h16_126 (chainL500k16h16_127)))))))

private theorem partL500k16h16_129 : entry false policyL500k16h16 16 16 254000 215569 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL500k16h16_130 : entry false policyL500k16h16 16 16 215569 170584 4 1675155 500000 1000000 = true := by
  decide +kernel

private theorem chainL500k16h16_131 : ChainAt false policyL500k16h16 16 16 170584 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 170584) < 500000)

private theorem chainL500k16h16_0 : ChainAt false policyL500k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL500k16h16_1 (ChainAt.cons partL500k16h16_2 (ChainAt.cons partL500k16h16_3 (ChainAt.cons partL500k16h16_4 (ChainAt.cons partL500k16h16_5 (chainL500k16h16_6)))))) (ChainAt.cons partL500k16h16_129 (ChainAt.cons partL500k16h16_130 (chainL500k16h16_131)))

private theorem coverL500k16h16 : Covers false policyL500k16h16 16 16 :=
  chainL500k16h16_0

theorem rangeL500k16h16 : Section 500 518 16 16 :=
  section_of (N:=500) (M:=518) (k:=16) (H:=16) (p:=11359) (u:=102759) (P:=36175) coverL500k16h16 tollL500k16h16 gainL500k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
