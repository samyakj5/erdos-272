module

public import Conjectures.Erdos272.PondForceChain

/-! Refined column bounds for boards 538 to 574, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP538k15h15 : Mid.Policy := ⟨538, 574, 37, 15, 10577, 96769, false⟩

private theorem gainP538k15h15 : WorstPoint.Gram.checkGain false 15 29927 538 37 = true := by
  decide +kernel

private theorem tollP538k15h15 : WorstPoint.crestToll policyP538k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP538k15h15_0 : entry false policyP538k15h15 15 15 254000 246284 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partP538k15h15_1 : entry false policyP538k15h15 15 15 246284 240660 2 1990083 0 1000000 = true := by
  decide +kernel

private theorem partP538k15h15_2 : entry false policyP538k15h15 15 15 240660 235298 2 1967287 0 1000000 = true := by
  decide +kernel

private theorem partP538k15h15_3 : entry false policyP538k15h15 15 15 235298 230446 3 1945303 0 1000000 = true := by
  decide +kernel

private theorem partP538k15h15_4 : entry false policyP538k15h15 15 15 230446 225384 3 1925193 0 1000000 = true := by
  decide +kernel

private theorem partP538k15h15_5 : entry false policyP538k15h15 15 15 225384 221159 3 1903987 0 1000000 = true := by
  decide +kernel

private theorem partP538k15h15_6 : entry false policyP538k15h15 15 15 221159 217491 3 1886103 0 1000000 = true := by
  decide +kernel

private theorem partP538k15h15_7 : entry false policyP538k15h15 15 15 217491 215093 3 1870439 0 1000000 = true := by
  decide +kernel

private theorem partP538k15h15_8 : entry false policyP538k15h15 15 15 215093 212594 3 1860127 0 1000000 = true := by
  decide +kernel

private theorem partP538k15h15_9 : entry false policyP538k15h15 15 15 212594 210812 3 1849319 0 1000000 = true := by
  decide +kernel

private theorem partP538k15h15_11 : entry false policyP538k15h15 15 15 210812 192355 3 1841573 0 302041 = true := by
  decide +kernel

private theorem partP538k15h15_12 : entry false policyP538k15h15 15 15 192355 183695 3 1759333 0 302041 = true := by
  decide +kernel

private theorem partP538k15h15_13 : entry false policyP538k15h15 15 15 183695 174789 3 1719389 0 302041 = true := by
  decide +kernel

private theorem partP538k15h15_14 : entry false policyP538k15h15 15 15 174789 168754 3 1677313 0 302041 = true := by
  decide +kernel

private theorem partP538k15h15_15 : entry false policyP538k15h15 15 15 168754 164799 3 1648189 0 302041 = true := by
  decide +kernel

private theorem partP538k15h15_16 : entry false policyP538k15h15 15 15 164799 162249 3 1628819 0 302041 = true := by
  decide +kernel

private theorem partP538k15h15_17 : entry false policyP538k15h15 15 15 162249 160297 3 1616207 0 302041 = true := by
  decide +kernel

private theorem partP538k15h15_19 : entry false policyP538k15h15 15 15 160297 147335 3 1606487 0 151020 = true := by
  decide +kernel

private theorem partP538k15h15_20 : entry false policyP538k15h15 15 15 147335 138087 3 1540371 0 151020 = true := by
  decide +kernel

private theorem partP538k15h15_21 : entry false policyP538k15h15 15 15 138087 130922 3 1491405 0 151020 = true := by
  decide +kernel

private theorem partP538k15h15_22 : entry false policyP538k15h15 15 15 130922 126279 3 1452327 0 151020 = true := by
  decide +kernel

private theorem partP538k15h15_23 : entry false policyP538k15h15 15 15 126279 123367 4 1426433 0 151020 = true := by
  decide +kernel

private theorem partP538k15h15_24 : entry false policyP538k15h15 15 15 123367 113625 4 1409947 0 151020 = true := by
  decide +kernel

private theorem partP538k15h15_25 : entry false policyP538k15h15 15 15 113625 101206 4 1353335 0 151020 = true := by
  decide +kernel

private theorem partP538k15h15_26 : entry false policyP538k15h15 15 15 101206 90033 4 1277517 0 151020 = true := by
  decide +kernel

private theorem partP538k15h15_27 : entry false policyP538k15h15 15 15 90033 82250 4 1205221 0 151020 = true := by
  decide +kernel

private theorem partP538k15h15_28 : entry false policyP538k15h15 15 15 82250 76692 4 1152173 0 151020 = true := by
  decide +kernel

private theorem partP538k15h15_29 : entry false policyP538k15h15 15 15 76692 73127 4 1112735 0 151020 = true := by
  decide +kernel

private theorem partP538k15h15_30 : entry false policyP538k15h15 15 15 73127 70901 4 1086683 0 151020 = true := by
  decide +kernel

private theorem partP538k15h15_31 : entry false policyP538k15h15 15 15 70901 69444 4 1070091 0 151020 = true := by
  decide +kernel

private theorem partP538k15h15_33 : entry false policyP538k15h15 15 15 69444 61343 4 1059091 0 75081 = true := by
  decide +kernel

private theorem partP538k15h15_34 : entry false policyP538k15h15 15 15 61343 55965 5 995703 0 75081 = true := by
  decide +kernel

private theorem partP538k15h15_35 : entry false policyP538k15h15 15 15 55965 51350 5 951279 0 75081 = true := by
  decide +kernel

private theorem partP538k15h15_36 : entry false policyP538k15h15 15 15 51350 47977 5 911423 0 75081 = true := by
  decide +kernel

private theorem partP538k15h15_37 : entry false policyP538k15h15 15 15 47977 45453 5 881149 0 75081 = true := by
  decide +kernel

private theorem partP538k15h15_38 : entry false policyP538k15h15 15 15 45453 43585 5 857791 0 75081 = true := by
  decide +kernel

private theorem partP538k15h15_40 : entry false policyP538k15h15 15 15 43585 37905 5 840083 0 37540 = true := by
  decide +kernel

private theorem partP538k15h15_41 : entry false policyP538k15h15 15 15 37905 33835 5 783771 0 37540 = true := by
  decide +kernel

private theorem partP538k15h15_42 : entry false policyP538k15h15 15 15 33835 30870 5 740773 0 37540 = true := by
  decide +kernel

private theorem partP538k15h15_43 : entry false policyP538k15h15 15 15 30870 26286 4 707796 0 37540 = true := by
  decide +kernel

private theorem partP538k15h15_44 : entry false policyP538k15h15 15 15 26286 16157 4 653520 0 37540 = true := by
  decide +kernel

private theorem partP538k15h15_45 : entry false policyP538k15h15 15 15 16157 0 3 513442 0 37540 = true := by
  decide +kernel

private theorem chainP538k15h15_41 : ChainAt false policyP538k15h15 15 15 37905 0 37540 :=
  ChainAt.cons partP538k15h15_41 (ChainAt.cons partP538k15h15_42 (ChainAt.cons partP538k15h15_43 (ChainAt.cons partP538k15h15_44 (ChainAt.endAt partP538k15h15_45))))

private theorem partP538k15h15_46 : entry false policyP538k15h15 15 15 43585 35463 5 714651 37540 75081 = true := by
  decide +kernel

private theorem partP538k15h15_47 : entry false policyP538k15h15 15 15 35463 29263 5 602313 37540 75081 = true := by
  decide +kernel

private theorem partP538k15h15_48 : entry false policyP538k15h15 15 15 29263 17065 4 496644 37540 75081 = true := by
  decide +kernel

private theorem chainP538k15h15_49 : ChainAt false policyP538k15h15 15 15 17065 37540 75081 :=
  ChainAt.close (by decide +kernel : min 75081 (Maple.exteriorCost 17065) < 37540)

private theorem chainP538k15h15_47 : ChainAt false policyP538k15h15 15 15 35463 37540 75081 :=
  ChainAt.cons partP538k15h15_47 (ChainAt.cons partP538k15h15_48 (chainP538k15h15_49))

private theorem chainP538k15h15_39 : ChainAt false policyP538k15h15 15 15 43585 0 75081 :=
  ChainAt.split (mid:=37540) (ChainAt.cons partP538k15h15_40 (chainP538k15h15_41)) (ChainAt.cons partP538k15h15_46 (chainP538k15h15_47))

private theorem partP538k15h15_50 : entry false policyP538k15h15 15 15 69444 58347 4 885235 75081 151020 = true := by
  decide +kernel

private theorem partP538k15h15_51 : entry false policyP538k15h15 15 15 58347 46449 5 751363 75081 151020 = true := by
  decide +kernel

private theorem partP538k15h15_52 : entry false policyP538k15h15 15 15 46449 32336 5 561471 75081 151020 = true := by
  decide +kernel

private theorem chainP538k15h15_53 : ChainAt false policyP538k15h15 15 15 32336 75081 151020 :=
  ChainAt.close (by decide +kernel : min 151020 (Maple.exteriorCost 32336) < 75081)

private theorem chainP538k15h15_32 : ChainAt false policyP538k15h15 15 15 69444 0 151020 :=
  ChainAt.split (mid:=75081) (ChainAt.cons partP538k15h15_33 (ChainAt.cons partP538k15h15_34 (ChainAt.cons partP538k15h15_35 (ChainAt.cons partP538k15h15_36 (ChainAt.cons partP538k15h15_37 (ChainAt.cons partP538k15h15_38 (chainP538k15h15_39))))))) (ChainAt.cons partP538k15h15_50 (ChainAt.cons partP538k15h15_51 (ChainAt.cons partP538k15h15_52 (chainP538k15h15_53))))

private theorem chainP538k15h15_27 : ChainAt false policyP538k15h15 15 15 90033 0 151020 :=
  ChainAt.cons partP538k15h15_27 (ChainAt.cons partP538k15h15_28 (ChainAt.cons partP538k15h15_29 (ChainAt.cons partP538k15h15_30 (ChainAt.cons partP538k15h15_31 (chainP538k15h15_32)))))

private theorem partP538k15h15_54 : entry false policyP538k15h15 15 15 160297 141157 3 1510295 151020 302041 = true := by
  decide +kernel

private theorem partP538k15h15_55 : entry false policyP538k15h15 15 15 141157 118225 4 1375489 151020 302041 = true := by
  decide +kernel

private theorem partP538k15h15_56 : entry false policyP538k15h15 15 15 118225 96086 4 1187195 151020 302041 = true := by
  decide +kernel

private theorem partP538k15h15_57 : entry false policyP538k15h15 15 15 96086 72559 4 955459 151020 302041 = true := by
  decide +kernel

private theorem partP538k15h15_58 : entry false policyP538k15h15 15 15 72559 43077 5 516833 151020 302041 = true := by
  decide +kernel

private theorem chainP538k15h15_59 : ChainAt false policyP538k15h15 15 15 43077 151020 302041 :=
  ChainAt.close (by decide +kernel : min 302041 (Maple.exteriorCost 43077) < 151020)

private theorem chainP538k15h15_18 : ChainAt false policyP538k15h15 15 15 160297 0 302041 :=
  ChainAt.split (mid:=151020) (ChainAt.cons partP538k15h15_19 (ChainAt.cons partP538k15h15_20 (ChainAt.cons partP538k15h15_21 (ChainAt.cons partP538k15h15_22 (ChainAt.cons partP538k15h15_23 (ChainAt.cons partP538k15h15_24 (ChainAt.cons partP538k15h15_25 (ChainAt.cons partP538k15h15_26 (chainP538k15h15_27))))))))) (ChainAt.cons partP538k15h15_54 (ChainAt.cons partP538k15h15_55 (ChainAt.cons partP538k15h15_56 (ChainAt.cons partP538k15h15_57 (ChainAt.cons partP538k15h15_58 (chainP538k15h15_59))))))

private theorem chainP538k15h15_13 : ChainAt false policyP538k15h15 15 15 183695 0 302041 :=
  ChainAt.cons partP538k15h15_13 (ChainAt.cons partP538k15h15_14 (ChainAt.cons partP538k15h15_15 (ChainAt.cons partP538k15h15_16 (ChainAt.cons partP538k15h15_17 (chainP538k15h15_18)))))

private theorem partP538k15h15_60 : entry false policyP538k15h15 15 15 210812 181000 3 1758683 302041 1000000 = true := by
  decide +kernel

private theorem partP538k15h15_61 : entry false policyP538k15h15 15 15 181000 146316 3 1528099 302041 1000000 = true := by
  decide +kernel

private theorem partP538k15h15_62 : entry false policyP538k15h15 15 15 146316 106106 4 1147269 302041 1000000 = true := by
  decide +kernel

private theorem chainP538k15h15_63 : ChainAt false policyP538k15h15 15 15 106106 302041 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 106106) < 302041)

private theorem chainP538k15h15_62 : ChainAt false policyP538k15h15 15 15 146316 302041 1000000 :=
  ChainAt.cons partP538k15h15_62 (chainP538k15h15_63)

private theorem chainP538k15h15_10 : ChainAt false policyP538k15h15 15 15 210812 0 1000000 :=
  ChainAt.split (mid:=302041) (ChainAt.cons partP538k15h15_11 (ChainAt.cons partP538k15h15_12 (chainP538k15h15_13))) (ChainAt.cons partP538k15h15_60 (ChainAt.cons partP538k15h15_61 (chainP538k15h15_62)))

private theorem coverP538k15h15 : Covers false policyP538k15h15 15 15 :=
  ChainAt.cons partP538k15h15_0 (ChainAt.cons partP538k15h15_1 (ChainAt.cons partP538k15h15_2 (ChainAt.cons partP538k15h15_3 (ChainAt.cons partP538k15h15_4 (ChainAt.cons partP538k15h15_5 (ChainAt.cons partP538k15h15_6 (ChainAt.cons partP538k15h15_7 (ChainAt.cons partP538k15h15_8 (ChainAt.cons partP538k15h15_9 (chainP538k15h15_10))))))))))

theorem rangeP538k15h15 : Section false 538 574 15 15 :=
  section_of (N:=538) (M:=574) (k:=15) (H:=15) (p:=10577) (u:=96769) (P:=29927) coverP538k15h15 tollP538k15h15 gainP538k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondForceCheck
