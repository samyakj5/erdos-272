module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 537, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS500k14h14 : Mid.Policy := ⟨500, 537, 37, 14, 11412, 99107, false⟩

private theorem gainS500k14h14 : WorstPoint.Gram.checkGain true 14 33355 500 38 = true := by
  decide +kernel

private theorem tollS500k14h14 : WorstPoint.crestToll policyS500k14h14 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS500k14h14_1 : entry true policyS500k14h14 14 14 254000 231088 3 1999 0 500000 = true := by
  decide +kernel

private theorem partS500k14h14_2 : entry true policyS500k14h14 14 14 231088 221769 3 1927867 0 500000 = true := by
  decide +kernel

private theorem partS500k14h14_3 : entry true policyS500k14h14 14 14 221769 217890 3 1888697 0 500000 = true := by
  decide +kernel

private theorem partS500k14h14_4 : entry true policyS500k14h14 14 14 217890 215588 3 1872149 0 500000 = true := by
  decide +kernel

private theorem partS500k14h14_6 : entry true policyS500k14h14 14 14 215588 200368 3 1862261 0 250000 = true := by
  decide +kernel

private theorem partS500k14h14_7 : entry true policyS500k14h14 14 14 200368 193171 3 1795501 0 250000 = true := by
  decide +kernel

private theorem partS500k14h14_8 : entry true policyS500k14h14 14 14 193171 189798 3 1763051 0 250000 = true := by
  decide +kernel

private theorem partS500k14h14_9 : entry true policyS500k14h14 14 14 189798 187834 3 1747635 0 250000 = true := by
  decide +kernel

private theorem partS500k14h14_11 : entry true policyS500k14h14 14 14 187834 174370 3 1738595 0 125000 = true := by
  decide +kernel

private theorem partS500k14h14_12 : entry true policyS500k14h14 14 14 174370 162795 3 1675307 0 125000 = true := by
  decide +kernel

private theorem partS500k14h14_13 : entry true policyS500k14h14 14 14 162795 154909 3 1618917 0 125000 = true := by
  decide +kernel

private theorem partS500k14h14_14 : entry true policyS500k14h14 14 14 154909 148689 3 1579341 0 125000 = true := by
  decide +kernel

private theorem partS500k14h14_15 : entry true policyS500k14h14 14 14 148689 143799 4 1547411 0 125000 = true := by
  decide +kernel

private theorem partS500k14h14_16 : entry true policyS500k14h14 14 14 143799 140494 4 1521835 0 125000 = true := by
  decide +kernel

private theorem partS500k14h14_17 : entry true policyS500k14h14 14 14 140494 137411 4 1504303 0 125000 = true := by
  decide +kernel

private theorem partS500k14h14_18 : entry true policyS500k14h14 14 14 137411 134116 4 1487761 0 125000 = true := by
  decide +kernel

private theorem partS500k14h14_19 : entry true policyS500k14h14 14 14 134116 131401 4 1469877 0 125000 = true := by
  decide +kernel

private theorem partS500k14h14_20 : entry true policyS500k14h14 14 14 131401 129074 4 1454973 0 125000 = true := by
  decide +kernel

private theorem partS500k14h14_22 : entry true policyS500k14h14 14 14 129074 116566 4 1442077 0 62500 = true := by
  decide +kernel

private theorem partS500k14h14_23 : entry true policyS500k14h14 14 14 116566 101343 4 1370673 0 62500 = true := by
  decide +kernel

private theorem partS500k14h14_24 : entry true policyS500k14h14 14 14 101343 88210 4 1278379 0 62500 = true := by
  decide +kernel

private theorem partS500k14h14_25 : entry true policyS500k14h14 14 14 88210 78919 4 1193009 0 62500 = true := by
  decide +kernel

private theorem partS500k14h14_26 : entry true policyS500k14h14 14 14 78919 72682 4 1128703 0 62500 = true := by
  decide +kernel

private theorem partS500k14h14_27 : entry true policyS500k14h14 14 14 72682 68362 5 1083385 0 62500 = true := by
  decide +kernel

private theorem partS500k14h14_28 : entry true policyS500k14h14 14 14 68362 64732 5 1050847 0 62500 = true := by
  decide +kernel

private theorem partS500k14h14_29 : entry true policyS500k14h14 14 14 64732 61598 5 1022701 0 62500 = true := by
  decide +kernel

private theorem partS500k14h14_30 : entry true policyS500k14h14 14 14 61598 58655 5 997759 0 62500 = true := by
  decide +kernel

private theorem partS500k14h14_31 : entry true policyS500k14h14 14 14 58655 56509 5 973753 0 62500 = true := by
  decide +kernel

private theorem partS500k14h14_32 : entry true policyS500k14h14 14 14 56509 54817 5 955867 0 62500 = true := by
  decide +kernel

private theorem partS500k14h14_33 : entry true policyS500k14h14 14 14 54817 53189 5 941523 0 62500 = true := by
  decide +kernel

private theorem partS500k14h14_35 : entry true policyS500k14h14 14 14 53189 49723 5 927511 0 31250 = true := by
  decide +kernel

private theorem partS500k14h14_36 : entry true policyS500k14h14 14 14 49723 47012 5 896949 0 31250 = true := by
  decide +kernel

private theorem partS500k14h14_37 : entry true policyS500k14h14 14 14 47012 44932 5 872293 0 31250 = true := by
  decide +kernel

private theorem partS500k14h14_38 : entry true policyS500k14h14 14 14 44932 43439 5 852889 0 31250 = true := by
  decide +kernel

private theorem partS500k14h14_40 : entry true policyS500k14h14 14 14 43439 39793 4 876929715610 0 15625 = true := by
  decide +kernel

private theorem partS500k14h14_41 : entry true policyS500k14h14 14 14 39793 33353 4 893301696228 0 15625 = true := by
  decide +kernel

private theorem partS500k14h14_42 : entry true policyS500k14h14 14 14 33353 21996 4 922595658108 0 15625 = true := by
  decide +kernel

private theorem partS500k14h14_43 : entry true policyS500k14h14 14 14 21996 1407 4 975491573732 0 15625 = true := by
  decide +kernel

private theorem partS500k14h14_44 : entry true policyS500k14h14 14 14 1407 0 2 155040 0 15625 = true := by
  decide +kernel

private theorem chainS500k14h14_41 : ChainAt true policyS500k14h14 14 14 39793 0 15625 :=
  ChainAt.cons partS500k14h14_41 (ChainAt.cons partS500k14h14_42 (ChainAt.cons partS500k14h14_43 (ChainAt.endAt partS500k14h14_44)))

private theorem partS500k14h14_45 : entry true policyS500k14h14 14 14 43439 40344 5 791897 15625 31250 = true := by
  decide +kernel

private theorem partS500k14h14_46 : entry true policyS500k14h14 14 14 40344 35005 4 829857588244 15625 31250 = true := by
  decide +kernel

private theorem partS500k14h14_47 : entry true policyS500k14h14 14 14 35005 25546 4 853811550406 15625 31250 = true := by
  decide +kernel

private theorem partS500k14h14_48 : entry true policyS500k14h14 14 14 25546 8530 4 897063466898 15625 31250 = true := by
  decide +kernel

private theorem partS500k14h14_49 : entry true policyS500k14h14 14 14 8530 0 2 147860 15625 31250 = true := by
  decide +kernel

private theorem chainS500k14h14_46 : ChainAt true policyS500k14h14 14 14 40344 15625 31250 :=
  ChainAt.cons partS500k14h14_46 (ChainAt.cons partS500k14h14_47 (ChainAt.cons partS500k14h14_48 (ChainAt.endAt partS500k14h14_49)))

private theorem chainS500k14h14_39 : ChainAt true policyS500k14h14 14 14 43439 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partS500k14h14_40 (chainS500k14h14_41)) (ChainAt.cons partS500k14h14_45 (chainS500k14h14_46))

private theorem partS500k14h14_50 : entry true policyS500k14h14 14 14 53189 46985 5 845275 31250 62500 = true := by
  decide +kernel

private theorem partS500k14h14_51 : entry true policyS500k14h14 14 14 46985 42116 5 778605 31250 62500 = true := by
  decide +kernel

private theorem partS500k14h14_52 : entry true policyS500k14h14 14 14 42116 38362 5 721537 31250 62500 = true := by
  decide +kernel

private theorem partS500k14h14_53 : entry true policyS500k14h14 14 14 38362 35050 4 673882 31250 62500 = true := by
  decide +kernel

private theorem partS500k14h14_54 : entry true policyS500k14h14 14 14 35050 27974 4 628488 31250 62500 = true := by
  decide +kernel

private theorem partS500k14h14_55 : entry true policyS500k14h14 14 14 27974 12262 4 516378 31250 62500 = true := by
  decide +kernel

private theorem chainS500k14h14_56 : ChainAt true policyS500k14h14 14 14 12262 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 12262) < 31250)

private theorem chainS500k14h14_34 : ChainAt true policyS500k14h14 14 14 53189 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partS500k14h14_35 (ChainAt.cons partS500k14h14_36 (ChainAt.cons partS500k14h14_37 (ChainAt.cons partS500k14h14_38 (chainS500k14h14_39))))) (ChainAt.cons partS500k14h14_50 (ChainAt.cons partS500k14h14_51 (ChainAt.cons partS500k14h14_52 (ChainAt.cons partS500k14h14_53 (ChainAt.cons partS500k14h14_54 (ChainAt.cons partS500k14h14_55 (chainS500k14h14_56)))))))

private theorem chainS500k14h14_27 : ChainAt true policyS500k14h14 14 14 72682 0 62500 :=
  ChainAt.cons partS500k14h14_27 (ChainAt.cons partS500k14h14_28 (ChainAt.cons partS500k14h14_29 (ChainAt.cons partS500k14h14_30 (ChainAt.cons partS500k14h14_31 (ChainAt.cons partS500k14h14_32 (ChainAt.cons partS500k14h14_33 (chainS500k14h14_34)))))))

private theorem partS500k14h14_57 : entry true policyS500k14h14 14 14 129074 108382 4 1387305 62500 125000 = true := by
  decide +kernel

private theorem partS500k14h14_58 : entry true policyS500k14h14 14 14 108382 91052 4 1247919 62500 125000 = true := by
  decide +kernel

private theorem partS500k14h14_59 : entry true policyS500k14h14 14 14 91052 78037 4 1116135 62500 125000 = true := by
  decide +kernel

private theorem partS500k14h14_60 : entry true policyS500k14h14 14 14 78037 68883 4 1004197 62500 125000 = true := by
  decide +kernel

private theorem partS500k14h14_61 : entry true policyS500k14h14 14 14 68883 62799 5 915975 62500 125000 = true := by
  decide +kernel

private theorem partS500k14h14_62 : entry true policyS500k14h14 14 14 62799 57792 5 851395 62500 125000 = true := by
  decide +kernel

private theorem partS500k14h14_63 : entry true policyS500k14h14 14 14 57792 52943 5 793551 62500 125000 = true := by
  decide +kernel

private theorem partS500k14h14_64 : entry true policyS500k14h14 14 14 52943 47603 5 732259 62500 125000 = true := by
  decide +kernel

private theorem partS500k14h14_65 : entry true policyS500k14h14 14 14 47603 41176 5 656569 62500 125000 = true := by
  decide +kernel

private theorem partS500k14h14_66 : entry true policyS500k14h14 14 14 41176 33889 5 547663 62500 125000 = true := by
  decide +kernel

private theorem partS500k14h14_67 : entry true policyS500k14h14 14 14 33889 18588 4 678063048582 62500 125000 = true := by
  decide +kernel

private theorem chainS500k14h14_68 : ChainAt true policyS500k14h14 14 14 18588 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 18588) < 62500)

private theorem chainS500k14h14_62 : ChainAt true policyS500k14h14 14 14 62799 62500 125000 :=
  ChainAt.cons partS500k14h14_62 (ChainAt.cons partS500k14h14_63 (ChainAt.cons partS500k14h14_64 (ChainAt.cons partS500k14h14_65 (ChainAt.cons partS500k14h14_66 (ChainAt.cons partS500k14h14_67 (chainS500k14h14_68))))))

private theorem chainS500k14h14_21 : ChainAt true policyS500k14h14 14 14 129074 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS500k14h14_22 (ChainAt.cons partS500k14h14_23 (ChainAt.cons partS500k14h14_24 (ChainAt.cons partS500k14h14_25 (ChainAt.cons partS500k14h14_26 (chainS500k14h14_27)))))) (ChainAt.cons partS500k14h14_57 (ChainAt.cons partS500k14h14_58 (ChainAt.cons partS500k14h14_59 (ChainAt.cons partS500k14h14_60 (ChainAt.cons partS500k14h14_61 (chainS500k14h14_62))))))

private theorem chainS500k14h14_13 : ChainAt true policyS500k14h14 14 14 162795 0 125000 :=
  ChainAt.cons partS500k14h14_13 (ChainAt.cons partS500k14h14_14 (ChainAt.cons partS500k14h14_15 (ChainAt.cons partS500k14h14_16 (ChainAt.cons partS500k14h14_17 (ChainAt.cons partS500k14h14_18 (ChainAt.cons partS500k14h14_19 (ChainAt.cons partS500k14h14_20 (chainS500k14h14_21))))))))

private theorem partS500k14h14_69 : entry true policyS500k14h14 14 14 187834 170019 3 1693003 125000 250000 = true := by
  decide +kernel

private theorem partS500k14h14_70 : entry true policyS500k14h14 14 14 170019 154942 3 1590219 125000 250000 = true := by
  decide +kernel

private theorem partS500k14h14_71 : entry true policyS500k14h14 14 14 154942 143532 4 1496603 125000 250000 = true := by
  decide +kernel

private theorem partS500k14h14_72 : entry true policyS500k14h14 14 14 143532 126047 4 1420769 125000 250000 = true := by
  decide +kernel

private theorem partS500k14h14_73 : entry true policyS500k14h14 14 14 126047 110261 4 1293873 125000 250000 = true := by
  decide +kernel

private theorem partS500k14h14_74 : entry true policyS500k14h14 14 14 110261 96729 4 1164219 125000 250000 = true := by
  decide +kernel

private theorem partS500k14h14_75 : entry true policyS500k14h14 14 14 96729 83081 4 1036131 125000 250000 = true := by
  decide +kernel

private theorem partS500k14h14_76 : entry true policyS500k14h14 14 14 83081 70370 4 880939 125000 250000 = true := by
  decide +kernel

private theorem partS500k14h14_77 : entry true policyS500k14h14 14 14 70370 54393 5 689075 125000 250000 = true := by
  decide +kernel

private theorem chainS500k14h14_78 : ChainAt true policyS500k14h14 14 14 54393 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 54393) < 125000)

private theorem chainS500k14h14_71 : ChainAt true policyS500k14h14 14 14 154942 125000 250000 :=
  ChainAt.cons partS500k14h14_71 (ChainAt.cons partS500k14h14_72 (ChainAt.cons partS500k14h14_73 (ChainAt.cons partS500k14h14_74 (ChainAt.cons partS500k14h14_75 (ChainAt.cons partS500k14h14_76 (ChainAt.cons partS500k14h14_77 (chainS500k14h14_78)))))))

private theorem chainS500k14h14_10 : ChainAt true policyS500k14h14 14 14 187834 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS500k14h14_11 (ChainAt.cons partS500k14h14_12 (chainS500k14h14_13))) (ChainAt.cons partS500k14h14_69 (ChainAt.cons partS500k14h14_70 (chainS500k14h14_71)))

private theorem partS500k14h14_79 : entry true policyS500k14h14 14 14 215588 190111 3 1808615 250000 500000 = true := by
  decide +kernel

private theorem partS500k14h14_80 : entry true policyS500k14h14 14 14 190111 178217 3 1641565 250000 500000 = true := by
  decide +kernel

private theorem partS500k14h14_81 : entry true policyS500k14h14 14 14 178217 160424 3 1554513 250000 500000 = true := by
  decide +kernel

private theorem partS500k14h14_82 : entry true policyS500k14h14 14 14 160424 136773 4 1408763 250000 500000 = true := by
  decide +kernel

private theorem partS500k14h14_83 : entry true policyS500k14h14 14 14 136773 108631 4 1167095 250000 500000 = true := by
  decide +kernel

private theorem chainS500k14h14_84 : ChainAt true policyS500k14h14 14 14 108631 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 108631) < 250000)

private theorem chainS500k14h14_5 : ChainAt true policyS500k14h14 14 14 215588 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS500k14h14_6 (ChainAt.cons partS500k14h14_7 (ChainAt.cons partS500k14h14_8 (ChainAt.cons partS500k14h14_9 (chainS500k14h14_10))))) (ChainAt.cons partS500k14h14_79 (ChainAt.cons partS500k14h14_80 (ChainAt.cons partS500k14h14_81 (ChainAt.cons partS500k14h14_82 (ChainAt.cons partS500k14h14_83 (chainS500k14h14_84))))))

private theorem partS500k14h14_85 : entry true policyS500k14h14 14 14 254000 209828 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS500k14h14_86 : entry true policyS500k14h14 14 14 209828 161155 4 1602705 500000 1000000 = true := by
  decide +kernel

private theorem chainS500k14h14_87 : ChainAt true policyS500k14h14 14 14 161155 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 161155) < 500000)

private theorem chainS500k14h14_0 : ChainAt true policyS500k14h14 14 14 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS500k14h14_1 (ChainAt.cons partS500k14h14_2 (ChainAt.cons partS500k14h14_3 (ChainAt.cons partS500k14h14_4 (chainS500k14h14_5))))) (ChainAt.cons partS500k14h14_85 (ChainAt.cons partS500k14h14_86 (chainS500k14h14_87)))

private theorem coverS500k14h14 : Covers true policyS500k14h14 14 14 :=
  chainS500k14h14_0

theorem rangeS500k14h14 : Section true 500 537 14 14 :=
  section_of (N:=500) (M:=537) (k:=14) (H:=14) (p:=11412) (u:=99107) (P:=33355) coverS500k14h14 tollS500k14h14 gainS500k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
