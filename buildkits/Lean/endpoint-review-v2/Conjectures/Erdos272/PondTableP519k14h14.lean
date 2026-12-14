module

public import Conjectures.Erdos272.PondForceChain

/-! Refined column bounds for boards 519 to 537, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP519k14h14 : Mid.Policy := ⟨519, 537, 37, 14, 9983, 96593, false⟩

private theorem gainP519k14h14 : WorstPoint.Gram.checkGain false 14 27954 519 19 = true := by
  decide +kernel

private theorem tollP519k14h14 : WorstPoint.crestToll policyP519k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP519k14h14_0 : entry false policyP519k14h14 14 14 254000 236236 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partP519k14h14_1 : entry false policyP519k14h14 14 14 236236 221513 2 1949167 0 1000000 = true := by
  decide +kernel

private theorem partP519k14h14_2 : entry false policyP519k14h14 14 14 221513 211251 2 1887609 0 1000000 = true := by
  decide +kernel

private theorem partP519k14h14_3 : entry false policyP519k14h14 14 14 211251 204724 2 1843483 0 1000000 = true := by
  decide +kernel

private theorem partP519k14h14_4 : entry false policyP519k14h14 14 14 204724 200663 2 1814859 0 1000000 = true := by
  decide +kernel

private theorem partP519k14h14_5 : entry false policyP519k14h14 14 14 200663 198413 2 1796819 0 1000000 = true := by
  decide +kernel

private theorem partP519k14h14_7 : entry false policyP519k14h14 14 14 198413 181679 3 1786745 0 272873 = true := by
  decide +kernel

private theorem partP519k14h14_8 : entry false policyP519k14h14 14 14 181679 168486 3 1709955 0 272873 = true := by
  decide +kernel

private theorem partP519k14h14_9 : entry false policyP519k14h14 14 14 168486 159234 3 1646883 0 272873 = true := by
  decide +kernel

private theorem partP519k14h14_10 : entry false policyP519k14h14 14 14 159234 152790 3 1601167 0 272873 = true := by
  decide +kernel

private theorem partP519k14h14_11 : entry false policyP519k14h14 14 14 152790 148743 3 1568537 0 272873 = true := by
  decide +kernel

private theorem partP519k14h14_12 : entry false policyP519k14h14 14 14 148743 145418 3 1547691 0 272873 = true := by
  decide +kernel

private theorem partP519k14h14_13 : entry false policyP519k14h14 14 14 145418 142997 3 1530351 0 272873 = true := by
  decide +kernel

private theorem partP519k14h14_15 : entry false policyP519k14h14 14 14 142997 128962 3 1517599 0 136436 = true := by
  decide +kernel

private theorem partP519k14h14_16 : entry false policyP519k14h14 14 14 128962 117647 3 1441453 0 136436 = true := by
  decide +kernel

private theorem partP519k14h14_17 : entry false policyP519k14h14 14 14 117647 103232 3 1376991 0 136436 = true := by
  decide +kernel

private theorem partP519k14h14_18 : entry false policyP519k14h14 14 14 103232 88969 4 1290191 0 136436 = true := by
  decide +kernel

private theorem partP519k14h14_19 : entry false policyP519k14h14 14 14 88969 77337 4 1198109 0 136436 = true := by
  decide +kernel

private theorem partP519k14h14_20 : entry false policyP519k14h14 14 14 77337 69203 4 1117383 0 136436 = true := by
  decide +kernel

private theorem partP519k14h14_21 : entry false policyP519k14h14 14 14 69203 63541 4 1057261 0 136436 = true := by
  decide +kernel

private theorem partP519k14h14_22 : entry false policyP519k14h14 14 14 63541 59679 4 1013295 0 136436 = true := by
  decide +kernel

private theorem partP519k14h14_23 : entry false policyP519k14h14 14 14 59679 56092 4 982173 0 136436 = true := by
  decide +kernel

private theorem partP519k14h14_24 : entry false policyP519k14h14 14 14 56092 53125 4 952351 0 136436 = true := by
  decide +kernel

private theorem partP519k14h14_25 : entry false policyP519k14h14 14 14 53125 50735 4 926957 0 136436 = true := by
  decide +kernel

private theorem partP519k14h14_26 : entry false policyP519k14h14 14 14 50735 48469 4 905979 0 136436 = true := by
  decide +kernel

private theorem partP519k14h14_27 : entry false policyP519k14h14 14 14 48469 46630 4 885629 0 136436 = true := by
  decide +kernel

private theorem partP519k14h14_28 : entry false policyP519k14h14 14 14 46630 45085 4 868761 0 136436 = true := by
  decide +kernel

private theorem partP519k14h14_30 : entry false policyP519k14h14 14 14 45085 38968 4 854331 0 47325 = true := by
  decide +kernel

private theorem partP519k14h14_31 : entry false policyP519k14h14 14 14 38968 35084 4 794615 0 47325 = true := by
  decide +kernel

private theorem partP519k14h14_32 : entry false policyP519k14h14 14 14 35084 32827 4 754231 0 47325 = true := by
  decide +kernel

private theorem partP519k14h14_34 : entry false policyP519k14h14 14 14 32827 29760 4 729731 0 23662 = true := by
  decide +kernel

private theorem partP519k14h14_35 : entry false policyP519k14h14 14 14 29760 27170 4 965831660874 0 23662 = true := by
  decide +kernel

private theorem partP519k14h14_36 : entry false policyP519k14h14 14 14 27170 22168 4 978057642390 0 23662 = true := by
  decide +kernel

private theorem partP519k14h14_37 : entry false policyP519k14h14 14 14 22168 12421 4 1001923602480 0 23662 = true := by
  decide +kernel

private theorem partP519k14h14_38 : entry false policyP519k14h14 14 14 12421 0 2 450800 0 23662 = true := by
  decide +kernel

private theorem partP519k14h14_39 : entry false policyP519k14h14 14 14 32827 27909 4 633855 23662 47325 = true := by
  decide +kernel

private theorem partP519k14h14_40 : entry false policyP519k14h14 14 14 27909 20732 4 561724 23662 47325 = true := by
  decide +kernel

private theorem partP519k14h14_41 : entry false policyP519k14h14 14 14 20732 2253 4 432662 23662 47325 = true := by
  decide +kernel

private theorem chainP519k14h14_42 : ChainAt false policyP519k14h14 14 14 2253 23662 47325 :=
  ChainAt.close (by decide +kernel : min 47325 (Maple.exteriorCost 2253) < 23662)

private theorem chainP519k14h14_33 : ChainAt false policyP519k14h14 14 14 32827 0 47325 :=
  ChainAt.split (mid:=23662) (ChainAt.cons partP519k14h14_34 (ChainAt.cons partP519k14h14_35 (ChainAt.cons partP519k14h14_36 (ChainAt.cons partP519k14h14_37 (ChainAt.endAt partP519k14h14_38))))) (ChainAt.cons partP519k14h14_39 (ChainAt.cons partP519k14h14_40 (ChainAt.cons partP519k14h14_41 (chainP519k14h14_42))))

private theorem partP519k14h14_43 : entry false policyP519k14h14 14 14 45085 36767 4 692711 47325 136436 = true := by
  decide +kernel

private theorem partP519k14h14_44 : entry false policyP519k14h14 14 14 36767 29303 4 567231 47325 136436 = true := by
  decide +kernel

private theorem partP519k14h14_45 : entry false policyP519k14h14 14 14 29303 17286 4 414622 47325 136436 = true := by
  decide +kernel

private theorem chainP519k14h14_46 : ChainAt false policyP519k14h14 14 14 17286 47325 136436 :=
  ChainAt.close (by decide +kernel : min 136436 (Maple.exteriorCost 17286) < 47325)

private theorem chainP519k14h14_29 : ChainAt false policyP519k14h14 14 14 45085 0 136436 :=
  ChainAt.split (mid:=47325) (ChainAt.cons partP519k14h14_30 (ChainAt.cons partP519k14h14_31 (ChainAt.cons partP519k14h14_32 (chainP519k14h14_33)))) (ChainAt.cons partP519k14h14_43 (ChainAt.cons partP519k14h14_44 (ChainAt.cons partP519k14h14_45 (chainP519k14h14_46))))

private theorem chainP519k14h14_27 : ChainAt false policyP519k14h14 14 14 48469 0 136436 :=
  ChainAt.cons partP519k14h14_27 (ChainAt.cons partP519k14h14_28 (chainP519k14h14_29))

private theorem partP519k14h14_47 : entry false policyP519k14h14 14 14 142997 115297 3 1405227 136436 272873 = true := by
  decide +kernel

private theorem partP519k14h14_48 : entry false policyP519k14h14 14 14 115297 93439 4 1187667 136436 272873 = true := by
  decide +kernel

private theorem partP519k14h14_49 : entry false policyP519k14h14 14 14 93439 69099 4 969245 136436 272873 = true := by
  decide +kernel

private theorem partP519k14h14_50 : entry false policyP519k14h14 14 14 69099 42293 4 575457 136436 272873 = true := by
  decide +kernel

private theorem chainP519k14h14_51 : ChainAt false policyP519k14h14 14 14 42293 136436 272873 :=
  ChainAt.close (by decide +kernel : min 272873 (Maple.exteriorCost 42293) < 136436)

private theorem chainP519k14h14_14 : ChainAt false policyP519k14h14 14 14 142997 0 272873 :=
  ChainAt.split (mid:=136436) (ChainAt.cons partP519k14h14_15 (ChainAt.cons partP519k14h14_16 (ChainAt.cons partP519k14h14_17 (ChainAt.cons partP519k14h14_18 (ChainAt.cons partP519k14h14_19 (ChainAt.cons partP519k14h14_20 (ChainAt.cons partP519k14h14_21 (ChainAt.cons partP519k14h14_22 (ChainAt.cons partP519k14h14_23 (ChainAt.cons partP519k14h14_24 (ChainAt.cons partP519k14h14_25 (ChainAt.cons partP519k14h14_26 (chainP519k14h14_27))))))))))))) (ChainAt.cons partP519k14h14_47 (ChainAt.cons partP519k14h14_48 (ChainAt.cons partP519k14h14_49 (ChainAt.cons partP519k14h14_50 (chainP519k14h14_51)))))

private theorem chainP519k14h14_13 : ChainAt false policyP519k14h14 14 14 145418 0 272873 :=
  ChainAt.cons partP519k14h14_13 (chainP519k14h14_14)

private theorem partP519k14h14_52 : entry false policyP519k14h14 14 14 198413 170869 3 1686293 272873 1000000 = true := by
  decide +kernel

private theorem partP519k14h14_53 : entry false policyP519k14h14 14 14 170869 134031 3 1472029 272873 1000000 = true := by
  decide +kernel

private theorem partP519k14h14_54 : entry false policyP519k14h14 14 14 134031 94354 4 1060013 272873 1000000 = true := by
  decide +kernel

private theorem chainP519k14h14_55 : ChainAt false policyP519k14h14 14 14 94354 272873 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 94354) < 272873)

private theorem chainP519k14h14_6 : ChainAt false policyP519k14h14 14 14 198413 0 1000000 :=
  ChainAt.split (mid:=272873) (ChainAt.cons partP519k14h14_7 (ChainAt.cons partP519k14h14_8 (ChainAt.cons partP519k14h14_9 (ChainAt.cons partP519k14h14_10 (ChainAt.cons partP519k14h14_11 (ChainAt.cons partP519k14h14_12 (chainP519k14h14_13))))))) (ChainAt.cons partP519k14h14_52 (ChainAt.cons partP519k14h14_53 (ChainAt.cons partP519k14h14_54 (chainP519k14h14_55))))

private theorem coverP519k14h14 : Covers false policyP519k14h14 14 14 :=
  ChainAt.cons partP519k14h14_0 (ChainAt.cons partP519k14h14_1 (ChainAt.cons partP519k14h14_2 (ChainAt.cons partP519k14h14_3 (ChainAt.cons partP519k14h14_4 (ChainAt.cons partP519k14h14_5 (chainP519k14h14_6))))))

theorem rangeP519k14h14 : Section false 519 537 14 14 :=
  section_of (N:=519) (M:=537) (k:=14) (H:=14) (p:=9983) (u:=96593) (P:=27954) coverP519k14h14 tollP519k14h14 gainP519k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondForceCheck
