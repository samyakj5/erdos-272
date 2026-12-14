module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 475 to 499, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP475k20h20 : Mid.Policy := ⟨475, 499, 36, 20, 13895, 102059, false⟩

private theorem gainP475k20h20 : WorstPoint.Gram.checkGain false 20 37255 475 25 = true := by
  decide +kernel

private theorem tollP475k20h20 : WorstPoint.crestToll policyP475k20h20 20 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP475k20h20_1 : entry false policyP475k20h20 20 20 254000 248959 5 1000 0 500000 = true := by
  decide +kernel

private theorem partP475k20h20_3 : entry false policyP475k20h20 20 20 248959 238543 5 1999 0 250000 = true := by
  decide +kernel

private theorem partP475k20h20_4 : entry false policyP475k20h20 20 20 238543 235562 5 1958637 0 250000 = true := by
  decide +kernel

private theorem partP475k20h20_5 : entry false policyP475k20h20 20 20 235562 233764 5 1946391 0 250000 = true := by
  decide +kernel

private theorem partP475k20h20_7 : entry false policyP475k20h20 20 20 233764 225810 5 1938967 0 125000 = true := by
  decide +kernel

private theorem partP475k20h20_8 : entry false policyP475k20h20 20 20 225810 218555 5 1905781 0 125000 = true := by
  decide +kernel

private theorem partP475k20h20_9 : entry false policyP475k20h20 20 20 218555 215339 5 1874997 0 125000 = true := by
  decide +kernel

private theorem partP475k20h20_10 : entry false policyP475k20h20 20 20 215339 212959 5 1861187 0 125000 = true := by
  decide +kernel

private theorem partP475k20h20_12 : entry false policyP475k20h20 20 20 212959 205414 5 1850901 0 62500 = true := by
  decide +kernel

private theorem partP475k20h20_13 : entry false policyP475k20h20 20 20 205414 197070 5 181513999418 0 62500 = true := by
  decide +kernel

private theorem partP475k20h20_14 : entry false policyP475k20h20 20 20 197070 186318 5 208519989222 0 62500 = true := by
  decide +kernel

private theorem partP475k20h20_15 : entry false policyP475k20h20 20 20 186318 171974 5 243765975348 0 62500 = true := by
  decide +kernel

private theorem partP475k20h20_16 : entry false policyP475k20h20 20 20 171974 153169 5 291597955386 0 62500 = true := by
  decide +kernel

private theorem partP475k20h20_17 : entry false policyP475k20h20 20 20 153169 128315 5 355807926280 0 62500 = true := by
  decide +kernel

private theorem partP475k20h20_18 : entry false policyP475k20h20 20 20 128315 98642 5 443513881356 0 62500 = true := by
  decide +kernel

private theorem partP475k20h20_19 : entry false policyP475k20h20 20 20 98642 60802 5 552987814280 0 62500 = true := by
  decide +kernel

private theorem partP475k20h20_20 : entry false policyP475k20h20 20 20 60802 20969 5 701419692742 0 62500 = true := by
  decide +kernel

private theorem partP475k20h20_21 : entry false policyP475k20h20 20 20 20969 0 2 584228 0 62500 = true := by
  decide +kernel

private theorem chainP475k20h20_13 : ChainAt false policyP475k20h20 20 20 205414 0 62500 :=
  ChainAt.cons partP475k20h20_13 (ChainAt.cons partP475k20h20_14 (ChainAt.cons partP475k20h20_15 (ChainAt.cons partP475k20h20_16 (ChainAt.cons partP475k20h20_17 (ChainAt.cons partP475k20h20_18 (ChainAt.cons partP475k20h20_19 (ChainAt.cons partP475k20h20_20 (ChainAt.endAt partP475k20h20_21))))))))

private theorem partP475k20h20_22 : entry false policyP475k20h20 20 20 212959 203793 5 1839671 62500 125000 = true := by
  decide +kernel

private theorem partP475k20h20_23 : entry false policyP475k20h20 20 20 203793 193179 5 1796228 62500 125000 = true := by
  decide +kernel

private theorem partP475k20h20_24 : entry false policyP475k20h20 20 20 193179 178560 5 135744598 62500 125000 = true := by
  decide +kernel

private theorem partP475k20h20_25 : entry false policyP475k20h20 20 20 178560 160152 5 47365717684 62500 125000 = true := by
  decide +kernel

private theorem partP475k20h20_26 : entry false policyP475k20h20 20 20 160152 136908 5 108161679708 62500 125000 = true := by
  decide +kernel

private theorem partP475k20h20_27 : entry false policyP475k20h20 20 20 136908 107645 5 187213623410 62500 125000 = true := by
  decide +kernel

private theorem partP475k20h20_28 : entry false policyP475k20h20 20 20 107645 73433 5 290751533380 62500 125000 = true := by
  decide +kernel

private theorem partP475k20h20_29 : entry false policyP475k20h20 20 20 73433 37386 5 960996 62500 125000 = true := by
  decide +kernel

private theorem partP475k20h20_30 : entry false policyP475k20h20 20 20 37386 1420 3 467346 62500 125000 = true := by
  decide +kernel

private theorem chainP475k20h20_31 : ChainAt false policyP475k20h20 20 20 1420 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 1420) < 62500)

private theorem chainP475k20h20_23 : ChainAt false policyP475k20h20 20 20 203793 62500 125000 :=
  ChainAt.cons partP475k20h20_23 (ChainAt.cons partP475k20h20_24 (ChainAt.cons partP475k20h20_25 (ChainAt.cons partP475k20h20_26 (ChainAt.cons partP475k20h20_27 (ChainAt.cons partP475k20h20_28 (ChainAt.cons partP475k20h20_29 (ChainAt.cons partP475k20h20_30 (chainP475k20h20_31))))))))

private theorem chainP475k20h20_11 : ChainAt false policyP475k20h20 20 20 212959 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP475k20h20_12 (chainP475k20h20_13)) (ChainAt.cons partP475k20h20_22 (chainP475k20h20_23))

private theorem partP475k20h20_32 : entry false policyP475k20h20 20 20 233764 223934 5 1929135 125000 250000 = true := by
  decide +kernel

private theorem partP475k20h20_33 : entry false policyP475k20h20 20 20 223934 213504 5 1881485 125000 250000 = true := by
  decide +kernel

private theorem partP475k20h20_34 : entry false policyP475k20h20 20 20 213504 208883 5 1829347 125000 250000 = true := by
  decide +kernel

private theorem partP475k20h20_35 : entry false policyP475k20h20 20 20 208883 205657 5 1805688 125000 250000 = true := by
  decide +kernel

private theorem partP475k20h20_36 : entry false policyP475k20h20 20 20 205657 201544 5 1788954 125000 250000 = true := by
  decide +kernel

private theorem partP475k20h20_37 : entry false policyP475k20h20 20 20 201544 197534 5 1767352 125000 250000 = true := by
  decide +kernel

private theorem partP475k20h20_38 : entry false policyP475k20h20 20 20 197534 189624 5 1745988 125000 250000 = true := by
  decide +kernel

private theorem partP475k20h20_39 : entry false policyP475k20h20 20 20 189624 181334 5 1702926 125000 250000 = true := by
  decide +kernel

private theorem partP475k20h20_40 : entry false policyP475k20h20 20 20 181334 170033 5 1656374 125000 250000 = true := by
  decide +kernel

private theorem partP475k20h20_41 : entry false policyP475k20h20 20 20 170033 156603 5 1590302 125000 250000 = true := by
  decide +kernel

private theorem partP475k20h20_42 : entry false policyP475k20h20 20 20 156603 141693 5 1507258 125000 250000 = true := by
  decide +kernel

private theorem partP475k20h20_43 : entry false policyP475k20h20 20 20 141693 120484 5 1408078 125000 250000 = true := by
  decide +kernel

private theorem partP475k20h20_44 : entry false policyP475k20h20 20 20 120484 95809 5 1250112 125000 250000 = true := by
  decide +kernel

private theorem partP475k20h20_45 : entry false policyP475k20h20 20 20 95809 63726 5 1026652 125000 250000 = true := by
  decide +kernel

private theorem partP475k20h20_46 : entry false policyP475k20h20 20 20 63726 17120 5 228620770180 125000 250000 = true := by
  decide +kernel

private theorem chainP475k20h20_47 : ChainAt false policyP475k20h20 20 20 17120 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 17120) < 125000)

private theorem chainP475k20h20_38 : ChainAt false policyP475k20h20 20 20 197534 125000 250000 :=
  ChainAt.cons partP475k20h20_38 (ChainAt.cons partP475k20h20_39 (ChainAt.cons partP475k20h20_40 (ChainAt.cons partP475k20h20_41 (ChainAt.cons partP475k20h20_42 (ChainAt.cons partP475k20h20_43 (ChainAt.cons partP475k20h20_44 (ChainAt.cons partP475k20h20_45 (ChainAt.cons partP475k20h20_46 (chainP475k20h20_47)))))))))

private theorem chainP475k20h20_6 : ChainAt false policyP475k20h20 20 20 233764 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP475k20h20_7 (ChainAt.cons partP475k20h20_8 (ChainAt.cons partP475k20h20_9 (ChainAt.cons partP475k20h20_10 (chainP475k20h20_11))))) (ChainAt.cons partP475k20h20_32 (ChainAt.cons partP475k20h20_33 (ChainAt.cons partP475k20h20_34 (ChainAt.cons partP475k20h20_35 (ChainAt.cons partP475k20h20_36 (ChainAt.cons partP475k20h20_37 (chainP475k20h20_38)))))))

private theorem partP475k20h20_48 : entry false policyP475k20h20 20 20 248959 227338 5 1999438 250000 500000 = true := by
  decide +kernel

private theorem partP475k20h20_49 : entry false policyP475k20h20 20 20 227338 217283 5 1878831 250000 500000 = true := by
  decide +kernel

private theorem partP475k20h20_50 : entry false policyP475k20h20 20 20 217283 214697 5 1818977 250000 500000 = true := by
  decide +kernel

private theorem partP475k20h20_52 : entry false policyP475k20h20 20 20 214697 206942 5 1803137 250000 375000 = true := by
  decide +kernel

private theorem partP475k20h20_53 : entry false policyP475k20h20 20 20 206942 199372 5 1754430 250000 375000 = true := by
  decide +kernel

private theorem partP475k20h20_54 : entry false policyP475k20h20 20 20 199372 187781 5 1704980 250000 375000 = true := by
  decide +kernel

private theorem partP475k20h20_55 : entry false policyP475k20h20 20 20 187781 175335 5 1625044 250000 375000 = true := by
  decide +kernel

private theorem partP475k20h20_56 : entry false policyP475k20h20 20 20 175335 156503 5 1532308 250000 375000 = true := by
  decide +kernel

private theorem partP475k20h20_57 : entry false policyP475k20h20 20 20 156503 134532 5 1373360 250000 375000 = true := by
  decide +kernel

private theorem partP475k20h20_58 : entry false policyP475k20h20 20 20 134532 103415 5 1139440 250000 375000 = true := by
  decide +kernel

private theorem chainP475k20h20_59 : ChainAt false policyP475k20h20 20 20 103415 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 103415) < 250000)

private theorem chainP475k20h20_58 : ChainAt false policyP475k20h20 20 20 134532 250000 375000 :=
  ChainAt.cons partP475k20h20_58 (chainP475k20h20_59)

private theorem partP475k20h20_60 : entry false policyP475k20h20 20 20 214697 199600 5 1753826 375000 500000 = true := by
  decide +kernel

private theorem partP475k20h20_61 : entry false policyP475k20h20 20 20 199600 179521 5 1624542 375000 500000 = true := by
  decide +kernel

private theorem partP475k20h20_62 : entry false policyP475k20h20 20 20 179521 152382 5 1414422 375000 500000 = true := by
  decide +kernel

private theorem partP475k20h20_63 : entry false policyP475k20h20 20 20 152382 103442 5 779740 375000 500000 = true := by
  decide +kernel

private theorem chainP475k20h20_64 : ChainAt false policyP475k20h20 20 20 103442 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 103442) < 375000)

private theorem chainP475k20h20_51 : ChainAt false policyP475k20h20 20 20 214697 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partP475k20h20_52 (ChainAt.cons partP475k20h20_53 (ChainAt.cons partP475k20h20_54 (ChainAt.cons partP475k20h20_55 (ChainAt.cons partP475k20h20_56 (ChainAt.cons partP475k20h20_57 (chainP475k20h20_58))))))) (ChainAt.cons partP475k20h20_60 (ChainAt.cons partP475k20h20_61 (ChainAt.cons partP475k20h20_62 (ChainAt.cons partP475k20h20_63 (chainP475k20h20_64)))))

private theorem chainP475k20h20_2 : ChainAt false policyP475k20h20 20 20 248959 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP475k20h20_3 (ChainAt.cons partP475k20h20_4 (ChainAt.cons partP475k20h20_5 (chainP475k20h20_6)))) (ChainAt.cons partP475k20h20_48 (ChainAt.cons partP475k20h20_49 (ChainAt.cons partP475k20h20_50 (chainP475k20h20_51))))

private theorem partP475k20h20_65 : entry false policyP475k20h20 20 20 254000 231824 5 1000 500000 1000000 = true := by
  decide +kernel

private theorem partP475k20h20_66 : entry false policyP475k20h20 20 20 231824 208505 5 1847133 500000 1000000 = true := by
  decide +kernel

private theorem partP475k20h20_67 : entry false policyP475k20h20 20 20 208505 177304 5 1584726 500000 1000000 = true := by
  decide +kernel

private theorem chainP475k20h20_68 : ChainAt false policyP475k20h20 20 20 177304 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 177304) < 500000)

private theorem chainP475k20h20_0 : ChainAt false policyP475k20h20 20 20 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP475k20h20_1 (chainP475k20h20_2)) (ChainAt.cons partP475k20h20_65 (ChainAt.cons partP475k20h20_66 (ChainAt.cons partP475k20h20_67 (chainP475k20h20_68))))

private theorem coverP475k20h20 : Covers false policyP475k20h20 20 20 :=
  chainP475k20h20_0

theorem rangeP475k20h20 : Section false 475 499 20 20 :=
  section_of (N:=475) (M:=499) (k:=20) (H:=20) (p:=13895) (u:=102059) (P:=37255) coverP475k20h20 tollP475k20h20 gainP475k20h20
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
