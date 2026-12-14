module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 728 to 739, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP728k20h20 : Mid.Policy := ⟨728, 739, 8, 5, 9326, 98878, false⟩

private theorem gainP728k20h20 : WorstPoint.Gram.checkGain false 20 43268 728 12 = true := by
  decide +kernel

private theorem tollP728k20h20 : WorstPoint.hitToll policyP728k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP728k20h20_0 : entry false policyP728k20h20 20 20 254000 146514 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_1 : entry false policyP728k20h20 20 20 146514 123624 5 1534287 0 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_2 : entry false policyP728k20h20 20 20 123624 108703 5 1409611 0 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_3 : entry false policyP728k20h20 20 20 108703 98025 5 1322007 0 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_4 : entry false policyP728k20h20 20 20 98025 91492 5 1255559 0 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_5 : entry false policyP728k20h20 20 20 91492 87782 5 1213107 0 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_6 : entry false policyP728k20h20 20 20 87782 85336 5 1188323 0 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_7 : entry false policyP728k20h20 20 20 85336 83827 5 1171695 0 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_8 : entry false policyP728k20h20 20 20 83827 83067 5 1161317 0 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_9 : entry false policyP728k20h20 20 20 83067 82680 5 1156055 0 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_10 : entry false policyP728k20h20 20 20 82680 82248 5 1153367 0 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_11 : entry false policyP728k20h20 20 20 82248 81989 5 1150359 0 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_13 : entry false policyP728k20h20 20 20 81989 77426 5 1148551 0 90109 = true := by
  decide +kernel

private theorem partP728k20h20_14 : entry false policyP728k20h20 20 20 77426 75122 5 1116222 0 90109 = true := by
  decide +kernel

private theorem partP728k20h20_15 : entry false policyP728k20h20 20 20 75122 72022 5 1099536 0 90109 = true := by
  decide +kernel

private theorem partP728k20h20_16 : entry false policyP728k20h20 20 20 72022 67511 5 1076678 0 90109 = true := by
  decide +kernel

private theorem partP728k20h20_17 : entry false policyP728k20h20 20 20 67511 61408 5 1042516 0 90109 = true := by
  decide +kernel

private theorem partP728k20h20_18 : entry false policyP728k20h20 20 20 61408 52885 5 994426 0 90109 = true := by
  decide +kernel

private theorem partP728k20h20_19 : entry false policyP728k20h20 20 20 52885 40742 4 923070 0 90109 = true := by
  decide +kernel

private theorem partP728k20h20_20 : entry false policyP728k20h20 20 20 40742 21935 4 810586 0 90109 = true := by
  decide +kernel

private theorem partP728k20h20_21 : entry false policyP728k20h20 20 20 21935 0 3 595620 0 90109 = true := by
  decide +kernel

private theorem chainP728k20h20_13 : ChainAt false policyP728k20h20 20 20 81989 0 90109 :=
  ChainAt.cons partP728k20h20_13 (ChainAt.cons partP728k20h20_14 (ChainAt.cons partP728k20h20_15 (ChainAt.cons partP728k20h20_16 (ChainAt.cons partP728k20h20_17 (ChainAt.cons partP728k20h20_18 (ChainAt.cons partP728k20h20_19 (ChainAt.cons partP728k20h20_20 (ChainAt.endAt partP728k20h20_21))))))))

private theorem partP728k20h20_22 : entry false policyP728k20h20 20 20 81989 80751 5 1148551 90109 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_23 : entry false policyP728k20h20 20 20 80751 80029 5 1139871 90109 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_24 : entry false policyP728k20h20 20 20 80029 79563 5 1134777 90109 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_25 : entry false policyP728k20h20 20 20 79563 79282 5 1131479 90109 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_27 : entry false policyP728k20h20 20 20 79282 77084 5 1129485 90109 131874 = true := by
  decide +kernel

private theorem partP728k20h20_28 : entry false policyP728k20h20 20 20 77084 75940 5 1113763 90109 131874 = true := by
  decide +kernel

private theorem partP728k20h20_29 : entry false policyP728k20h20 20 20 75940 75093 5 1105490 90109 131874 = true := by
  decide +kernel

private theorem partP728k20h20_30 : entry false policyP728k20h20 20 20 75093 73965 5 1099326 90109 131874 = true := by
  decide +kernel

private theorem partP728k20h20_31 : entry false policyP728k20h20 20 20 73965 72038 5 1091062 90109 131874 = true := by
  decide +kernel

private theorem partP728k20h20_32 : entry false policyP728k20h20 20 20 72038 69413 5 1076796 90109 131874 = true := by
  decide +kernel

private theorem partP728k20h20_33 : entry false policyP728k20h20 20 20 69413 65888 5 1057054 90109 131874 = true := by
  decide +kernel

private theorem partP728k20h20_34 : entry false policyP728k20h20 20 20 65888 60833 5 1029948 90109 131874 = true := by
  decide +kernel

private theorem partP728k20h20_35 : entry false policyP728k20h20 20 20 60833 53569 5 989774 90109 131874 = true := by
  decide +kernel

private theorem partP728k20h20_36 : entry false policyP728k20h20 20 20 53569 41063 5 929000 90109 131874 = true := by
  decide +kernel

private theorem chainP728k20h20_37 : ChainAt false policyP728k20h20 20 20 41063 90109 131874 :=
  ChainAt.close (by decide +kernel : min 131874 (Maple.exteriorCost 41063) < 90109)

private theorem chainP728k20h20_36 : ChainAt false policyP728k20h20 20 20 53569 90109 131874 :=
  ChainAt.cons partP728k20h20_36 (chainP728k20h20_37)

private theorem partP728k20h20_38 : entry false policyP728k20h20 20 20 79282 77436 5 1129485 131874 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_39 : entry false policyP728k20h20 20 20 77436 76165 5 1116295 131874 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_40 : entry false policyP728k20h20 20 20 76165 75093 5 1107123 131874 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_41 : entry false policyP728k20h20 20 20 75093 74263 5 1099327 131874 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_42 : entry false policyP728k20h20 20 20 74263 72655 5 1093250 131874 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_43 : entry false policyP728k20h20 20 20 72655 69962 5 1081384 131874 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_44 : entry false policyP728k20h20 20 20 69962 65501 5 1061214 131874 1000000 = true := by
  decide +kernel

private theorem partP728k20h20_45 : entry false policyP728k20h20 20 20 65501 57235 5 1026928 131874 1000000 = true := by
  decide +kernel

private theorem chainP728k20h20_46 : ChainAt false policyP728k20h20 20 20 57235 131874 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 57235) < 131874)

private theorem chainP728k20h20_26 : ChainAt false policyP728k20h20 20 20 79282 90109 1000000 :=
  ChainAt.split (mid:=131874) (ChainAt.cons partP728k20h20_27 (ChainAt.cons partP728k20h20_28 (ChainAt.cons partP728k20h20_29 (ChainAt.cons partP728k20h20_30 (ChainAt.cons partP728k20h20_31 (ChainAt.cons partP728k20h20_32 (ChainAt.cons partP728k20h20_33 (ChainAt.cons partP728k20h20_34 (ChainAt.cons partP728k20h20_35 (chainP728k20h20_36)))))))))) (ChainAt.cons partP728k20h20_38 (ChainAt.cons partP728k20h20_39 (ChainAt.cons partP728k20h20_40 (ChainAt.cons partP728k20h20_41 (ChainAt.cons partP728k20h20_42 (ChainAt.cons partP728k20h20_43 (ChainAt.cons partP728k20h20_44 (ChainAt.cons partP728k20h20_45 (chainP728k20h20_46)))))))))

private theorem chainP728k20h20_22 : ChainAt false policyP728k20h20 20 20 81989 90109 1000000 :=
  ChainAt.cons partP728k20h20_22 (ChainAt.cons partP728k20h20_23 (ChainAt.cons partP728k20h20_24 (ChainAt.cons partP728k20h20_25 (chainP728k20h20_26))))

private theorem chainP728k20h20_12 : ChainAt false policyP728k20h20 20 20 81989 0 1000000 :=
  ChainAt.split (mid:=90109) (chainP728k20h20_13) (chainP728k20h20_22)

private theorem coverP728k20h20 : Covers false policyP728k20h20 20 20 :=
  ChainAt.cons partP728k20h20_0 (ChainAt.cons partP728k20h20_1 (ChainAt.cons partP728k20h20_2 (ChainAt.cons partP728k20h20_3 (ChainAt.cons partP728k20h20_4 (ChainAt.cons partP728k20h20_5 (ChainAt.cons partP728k20h20_6 (ChainAt.cons partP728k20h20_7 (ChainAt.cons partP728k20h20_8 (ChainAt.cons partP728k20h20_9 (ChainAt.cons partP728k20h20_10 (ChainAt.cons partP728k20h20_11 (chainP728k20h20_12))))))))))))

theorem rangeP728k20h20 : Section false 728 739 20 20 :=
  section_of (p:=9326) (u:=98878) (P:=43268) coverP728k20h20 tollP728k20h20 gainP728k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
