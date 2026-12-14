module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 574, witness sizes 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS500k11h11 : Mid.Policy := ⟨500, 574, 37, 11, 9954, 94464, false⟩

private theorem gainS500k11h11 : WorstPoint.Gram.checkGain true 11 24635 500 75 = true := by
  decide +kernel

private theorem tollS500k11h11 : WorstPoint.crestToll policyS500k11h11 12 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS500k11h11_0 : entry true policyS500k11h11 11 11 254000 249201 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partS500k11h11_1 : entry true policyS500k11h11 11 11 249201 245613 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partS500k11h11_2 : entry true policyS500k11h11 11 11 245613 240722 2 1987377 0 1000000 = true := by
  decide +kernel

private theorem partS500k11h11_3 : entry true policyS500k11h11 11 11 240722 234627 2 1967539 0 1000000 = true := by
  decide +kernel

private theorem partS500k11h11_4 : entry true policyS500k11h11 11 11 234627 229593 2 1942535 0 1000000 = true := by
  decide +kernel

private theorem partS500k11h11_5 : entry true policyS500k11h11 11 11 229593 225617 2 1921637 0 1000000 = true := by
  decide +kernel

private theorem partS500k11h11_6 : entry true policyS500k11h11 11 11 225617 222356 2 1904969 0 1000000 = true := by
  decide +kernel

private theorem partS500k11h11_7 : entry true policyS500k11h11 11 11 222356 219509 2 1891187 0 1000000 = true := by
  decide +kernel

private theorem partS500k11h11_8 : entry true policyS500k11h11 11 11 219509 217123 2 1879073 0 1000000 = true := by
  decide +kernel

private theorem partS500k11h11_9 : entry true policyS500k11h11 11 11 217123 215004 2 1868861 0 1000000 = true := by
  decide +kernel

private theorem partS500k11h11_11 : entry true policyS500k11h11 11 11 215004 196166 2 1859743 0 312928 = true := by
  decide +kernel

private theorem partS500k11h11_12 : entry true policyS500k11h11 11 11 196166 188296 2 1776627 0 312928 = true := by
  decide +kernel

private theorem partS500k11h11_13 : entry true policyS500k11h11 11 11 188296 184170 2 1740725 0 312928 = true := by
  decide +kernel

private theorem partS500k11h11_14 : entry true policyS500k11h11 11 11 184170 177782 2 1721603 0 312928 = true := by
  decide +kernel

private theorem partS500k11h11_15 : entry true policyS500k11h11 11 11 177782 173844 2 1691571 0 312928 = true := by
  decide +kernel

private theorem partS500k11h11_16 : entry true policyS500k11h11 11 11 173844 171774 2 1672787 0 312928 = true := by
  decide +kernel

private theorem partS500k11h11_17 : entry true policyS500k11h11 11 11 171774 170179 2 1662827 0 312928 = true := by
  decide +kernel

private theorem partS500k11h11_19 : entry true policyS500k11h11 11 11 170179 158283 2 1655113 0 156464 = true := by
  decide +kernel

private theorem partS500k11h11_20 : entry true policyS500k11h11 11 11 158283 149551 2 1596393 0 156464 = true := by
  decide +kernel

private theorem partS500k11h11_21 : entry true policyS500k11h11 11 11 149551 142843 2 1551875 0 156464 = true := by
  decide +kernel

private theorem partS500k11h11_22 : entry true policyS500k11h11 11 11 142843 138586 2 1516785 0 156464 = true := by
  decide +kernel

private theorem partS500k11h11_23 : entry true policyS500k11h11 11 11 138586 136421 2 1494087 0 156464 = true := by
  decide +kernel

private theorem partS500k11h11_24 : entry true policyS500k11h11 11 11 136421 134968 2 1482411 0 156464 = true := by
  decide +kernel

private theorem partS500k11h11_26 : entry true policyS500k11h11 11 11 134968 124054 2 1474521 0 78232 = true := by
  decide +kernel

private theorem partS500k11h11_27 : entry true policyS500k11h11 11 11 124054 114076 2 1413855 0 78232 = true := by
  decide +kernel

private theorem partS500k11h11_28 : entry true policyS500k11h11 11 11 114076 102262 3 1356007 0 78232 = true := by
  decide +kernel

private theorem partS500k11h11_29 : entry true policyS500k11h11 11 11 102262 89646 3 1284139 0 78232 = true := by
  decide +kernel

private theorem partS500k11h11_30 : entry true policyS500k11h11 11 11 89646 77926 3 1202639 0 78232 = true := by
  decide +kernel

private theorem partS500k11h11_31 : entry true policyS500k11h11 11 11 77926 68417 3 1121611 0 78232 = true := by
  decide +kernel

private theorem partS500k11h11_32 : entry true policyS500k11h11 11 11 68417 61098 3 1051267 0 78232 = true := by
  decide +kernel

private theorem partS500k11h11_33 : entry true policyS500k11h11 11 11 61098 55841 3 993723 0 78232 = true := by
  decide +kernel

private theorem partS500k11h11_34 : entry true policyS500k11h11 11 11 55841 52294 3 950231 0 78232 = true := by
  decide +kernel

private theorem partS500k11h11_35 : entry true policyS500k11h11 11 11 52294 49849 3 919717 0 78232 = true := by
  decide +kernel

private theorem partS500k11h11_37 : entry true policyS500k11h11 11 11 49849 43067 4 898077 0 39116 = true := by
  decide +kernel

private theorem partS500k11h11_38 : entry true policyS500k11h11 11 11 43067 36486 4 835105 0 39116 = true := by
  decide +kernel

private theorem partS500k11h11_39 : entry true policyS500k11h11 11 11 36486 29931 4 769055 0 39116 = true := by
  decide +kernel

private theorem partS500k11h11_40 : entry true policyS500k11h11 11 11 29931 23837 4 697025 0 39116 = true := by
  decide +kernel

private theorem partS500k11h11_41 : entry true policyS500k11h11 11 11 23837 18383 4 622571 0 39116 = true := by
  decide +kernel

private theorem partS500k11h11_42 : entry true policyS500k11h11 11 11 18383 14210 4 547337 0 39116 = true := by
  decide +kernel

private theorem partS500k11h11_43 : entry true policyS500k11h11 11 11 14210 10182 4 481825 0 39116 = true := by
  decide +kernel

private theorem partS500k11h11_44 : entry true policyS500k11h11 11 11 10182 6499 4 408625 0 39116 = true := by
  decide +kernel

private theorem partS500k11h11_45 : entry true policyS500k11h11 11 11 6499 0 2 327466 0 39116 = true := by
  decide +kernel

private theorem chainS500k11h11_41 : ChainAt true policyS500k11h11 11 11 23837 0 39116 :=
  ChainAt.cons partS500k11h11_41 (ChainAt.cons partS500k11h11_42 (ChainAt.cons partS500k11h11_43 (ChainAt.cons partS500k11h11_44 (ChainAt.endAt partS500k11h11_45))))

private theorem partS500k11h11_46 : entry true policyS500k11h11 11 11 49849 40409 4 783789 39116 78232 = true := by
  decide +kernel

private theorem partS500k11h11_47 : entry true policyS500k11h11 11 11 40409 31007 4 666103 39116 78232 = true := by
  decide +kernel

private theorem partS500k11h11_48 : entry true policyS500k11h11 11 11 31007 19026 4 518325 39116 78232 = true := by
  decide +kernel

private theorem chainS500k11h11_49 : ChainAt true policyS500k11h11 11 11 19026 39116 78232 :=
  ChainAt.close (by decide +kernel : min 78232 (Maple.exteriorCost 19026) < 39116)

private theorem chainS500k11h11_36 : ChainAt true policyS500k11h11 11 11 49849 0 78232 :=
  ChainAt.split (mid:=39116) (ChainAt.cons partS500k11h11_37 (ChainAt.cons partS500k11h11_38 (ChainAt.cons partS500k11h11_39 (ChainAt.cons partS500k11h11_40 (chainS500k11h11_41))))) (ChainAt.cons partS500k11h11_46 (ChainAt.cons partS500k11h11_47 (ChainAt.cons partS500k11h11_48 (chainS500k11h11_49))))

private theorem chainS500k11h11_27 : ChainAt true policyS500k11h11 11 11 124054 0 78232 :=
  ChainAt.cons partS500k11h11_27 (ChainAt.cons partS500k11h11_28 (ChainAt.cons partS500k11h11_29 (ChainAt.cons partS500k11h11_30 (ChainAt.cons partS500k11h11_31 (ChainAt.cons partS500k11h11_32 (ChainAt.cons partS500k11h11_33 (ChainAt.cons partS500k11h11_34 (ChainAt.cons partS500k11h11_35 (chainS500k11h11_36)))))))))

private theorem partS500k11h11_50 : entry true policyS500k11h11 11 11 134968 118463 2 1409709 78232 156464 = true := by
  decide +kernel

private theorem partS500k11h11_51 : entry true policyS500k11h11 11 11 118463 102234 3 1299021 78232 156464 = true := by
  decide +kernel

private theorem partS500k11h11_52 : entry true policyS500k11h11 11 11 102234 85860 3 1178505 78232 156464 = true := by
  decide +kernel

private theorem partS500k11h11_53 : entry true policyS500k11h11 11 11 85860 71420 3 1040321 78232 156464 = true := by
  decide +kernel

private theorem partS500k11h11_54 : entry true policyS500k11h11 11 11 71420 60172 3 897227 78232 156464 = true := by
  decide +kernel

private theorem partS500k11h11_55 : entry true policyS500k11h11 11 11 60172 49572 3 762613 78232 156464 = true := by
  decide +kernel

private theorem partS500k11h11_56 : entry true policyS500k11h11 11 11 49572 34094 4 599389 78232 156464 = true := by
  decide +kernel

private theorem chainS500k11h11_57 : ChainAt true policyS500k11h11 11 11 34094 78232 156464 :=
  ChainAt.close (by decide +kernel : min 156464 (Maple.exteriorCost 34094) < 78232)

private theorem chainS500k11h11_51 : ChainAt true policyS500k11h11 11 11 118463 78232 156464 :=
  ChainAt.cons partS500k11h11_51 (ChainAt.cons partS500k11h11_52 (ChainAt.cons partS500k11h11_53 (ChainAt.cons partS500k11h11_54 (ChainAt.cons partS500k11h11_55 (ChainAt.cons partS500k11h11_56 (chainS500k11h11_57))))))

private theorem chainS500k11h11_25 : ChainAt true policyS500k11h11 11 11 134968 0 156464 :=
  ChainAt.split (mid:=78232) (ChainAt.cons partS500k11h11_26 (chainS500k11h11_27)) (ChainAt.cons partS500k11h11_50 (chainS500k11h11_51))

private theorem partS500k11h11_58 : entry true policyS500k11h11 11 11 170179 156468 2 1570557 156464 312928 = true := by
  decide +kernel

private theorem partS500k11h11_59 : entry true policyS500k11h11 11 11 156468 139621 2 1479695 156464 312928 = true := by
  decide +kernel

private theorem partS500k11h11_60 : entry true policyS500k11h11 11 11 139621 125152 2 1357231 156464 312928 = true := by
  decide +kernel

private theorem partS500k11h11_61 : entry true policyS500k11h11 11 11 125152 111686 3 1239149 156464 312928 = true := by
  decide +kernel

private theorem partS500k11h11_62 : entry true policyS500k11h11 11 11 111686 93558 3 1113661 156464 312928 = true := by
  decide +kernel

private theorem partS500k11h11_63 : entry true policyS500k11h11 11 11 93558 71578 3 903711 156464 312928 = true := by
  decide +kernel

private theorem chainS500k11h11_64 : ChainAt true policyS500k11h11 11 11 71578 156464 312928 :=
  ChainAt.close (by decide +kernel : min 312928 (Maple.exteriorCost 71578) < 156464)

private theorem chainS500k11h11_18 : ChainAt true policyS500k11h11 11 11 170179 0 312928 :=
  ChainAt.split (mid:=156464) (ChainAt.cons partS500k11h11_19 (ChainAt.cons partS500k11h11_20 (ChainAt.cons partS500k11h11_21 (ChainAt.cons partS500k11h11_22 (ChainAt.cons partS500k11h11_23 (ChainAt.cons partS500k11h11_24 (chainS500k11h11_25))))))) (ChainAt.cons partS500k11h11_58 (ChainAt.cons partS500k11h11_59 (ChainAt.cons partS500k11h11_60 (ChainAt.cons partS500k11h11_61 (ChainAt.cons partS500k11h11_62 (ChainAt.cons partS500k11h11_63 (chainS500k11h11_64)))))))

private theorem chainS500k11h11_13 : ChainAt true policyS500k11h11 11 11 188296 0 312928 :=
  ChainAt.cons partS500k11h11_13 (ChainAt.cons partS500k11h11_14 (ChainAt.cons partS500k11h11_15 (ChainAt.cons partS500k11h11_16 (ChainAt.cons partS500k11h11_17 (chainS500k11h11_18)))))

private theorem partS500k11h11_65 : entry true policyS500k11h11 11 11 215004 188615 2 1783393 312928 1000000 = true := by
  decide +kernel

private theorem partS500k11h11_66 : entry true policyS500k11h11 11 11 188615 164251 2 1582757 312928 1000000 = true := by
  decide +kernel

private theorem partS500k11h11_67 : entry true policyS500k11h11 11 11 164251 132452 2 1349389 312928 1000000 = true := by
  decide +kernel

private theorem partS500k11h11_68 : entry true policyS500k11h11 11 11 132452 83792 3 717483 312928 1000000 = true := by
  decide +kernel

private theorem chainS500k11h11_69 : ChainAt true policyS500k11h11 11 11 83792 312928 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 83792) < 312928)

private theorem chainS500k11h11_67 : ChainAt true policyS500k11h11 11 11 164251 312928 1000000 :=
  ChainAt.cons partS500k11h11_67 (ChainAt.cons partS500k11h11_68 (chainS500k11h11_69))

private theorem chainS500k11h11_10 : ChainAt true policyS500k11h11 11 11 215004 0 1000000 :=
  ChainAt.split (mid:=312928) (ChainAt.cons partS500k11h11_11 (ChainAt.cons partS500k11h11_12 (chainS500k11h11_13))) (ChainAt.cons partS500k11h11_65 (ChainAt.cons partS500k11h11_66 (chainS500k11h11_67)))

private theorem coverS500k11h11 : Covers true policyS500k11h11 11 11 :=
  ChainAt.cons partS500k11h11_0 (ChainAt.cons partS500k11h11_1 (ChainAt.cons partS500k11h11_2 (ChainAt.cons partS500k11h11_3 (ChainAt.cons partS500k11h11_4 (ChainAt.cons partS500k11h11_5 (ChainAt.cons partS500k11h11_6 (ChainAt.cons partS500k11h11_7 (ChainAt.cons partS500k11h11_8 (ChainAt.cons partS500k11h11_9 (chainS500k11h11_10))))))))))

theorem rangeS500k11h11 : Section true 500 574 11 11 :=
  section_of (N:=500) (M:=574) (k:=11) (H:=11) (p:=9954) (u:=94464) (P:=24635) coverS500k11h11 tollS500k11h11 gainS500k11h11
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
