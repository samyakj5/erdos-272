module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 728 to 739, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL728k20h20 : Mid.Policy := ⟨728, 739, 8, 5, 9326, 102251, false⟩

private theorem gainL728k20h20 : WorstPoint.Gram.checkGain true 19 49489 728 12 = true := by
  decide +kernel

private theorem tollL728k20h20 : WorstPoint.hitToll policyL728k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL728k20h20_0 : entry false policyL728k20h20 20 20 254000 143141 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_1 : entry false policyL728k20h20 20 20 143141 124214 5 1516561 0 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_2 : entry false policyL728k20h20 20 20 124214 111199 5 1412963 0 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_3 : entry false policyL728k20h20 20 20 111199 101489 5 1337063 0 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_4 : entry false policyL728k20h20 20 20 101489 95579 5 1277495 0 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_5 : entry false policyL728k20h20 20 20 95579 92078 5 1239837 0 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_6 : entry false policyL728k20h20 20 20 92078 90107 5 1216977 0 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_7 : entry false policyL728k20h20 20 20 90107 88655 5 1203915 0 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_8 : entry false policyL728k20h20 20 20 88655 87881 5 1194201 0 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_9 : entry false policyL728k20h20 20 20 87881 87413 5 1188991 0 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_10 : entry false policyL728k20h20 20 20 87413 87186 5 1185829 0 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_12 : entry false policyL728k20h20 20 20 87186 82272 5 1184293 0 96498 = true := by
  decide +kernel

private theorem partL728k20h20_13 : entry false policyL728k20h20 20 20 82272 78497 5 1150524 0 96498 = true := by
  decide +kernel

private theorem partL728k20h20_14 : entry false policyL728k20h20 20 20 78497 73596 5 1123894 0 96498 = true := by
  decide +kernel

private theorem partL728k20h20_15 : entry false policyL728k20h20 20 20 73596 66788 5 1088344 0 96498 = true := by
  decide +kernel

private theorem partL728k20h20_16 : entry false policyL728k20h20 20 20 66788 57637 5 1036936 0 96498 = true := by
  decide +kernel

private theorem partL728k20h20_17 : entry false policyL728k20h20 20 20 57637 44946 4 963510 0 96498 = true := by
  decide +kernel

private theorem partL728k20h20_18 : entry false policyL728k20h20 20 20 44946 26068 4 851220 0 96498 = true := by
  decide +kernel

private theorem partL728k20h20_19 : entry false policyL728k20h20 20 20 26068 0 3 649024 0 96498 = true := by
  decide +kernel

private theorem chainL728k20h20_13 : ChainAt false policyL728k20h20 20 20 82272 0 96498 :=
  ChainAt.cons partL728k20h20_13 (ChainAt.cons partL728k20h20_14 (ChainAt.cons partL728k20h20_15 (ChainAt.cons partL728k20h20_16 (ChainAt.cons partL728k20h20_17 (ChainAt.cons partL728k20h20_18 (ChainAt.endAt partL728k20h20_19))))))

private theorem partL728k20h20_20 : entry false policyL728k20h20 20 20 87186 85965 5 1184293 96498 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_21 : entry false policyL728k20h20 20 20 85965 85314 5 1175993 96498 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_22 : entry false policyL728k20h20 20 20 85314 84726 5 1171545 96498 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_23 : entry false policyL728k20h20 20 20 84726 84413 5 1167511 96498 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_25 : entry false policyL728k20h20 20 20 84413 82040 5 1165359 96498 141325 = true := by
  decide +kernel

private theorem partL728k20h20_26 : entry false policyL728k20h20 20 20 82040 80215 5 1148906 96498 141325 = true := by
  decide +kernel

private theorem partL728k20h20_27 : entry false policyL728k20h20 20 20 80215 77860 5 1136092 96498 141325 = true := by
  decide +kernel

private theorem partL728k20h20_28 : entry false policyL728k20h20 20 20 77860 74851 5 1119338 96498 141325 = true := by
  decide +kernel

private theorem partL728k20h20_29 : entry false policyL728k20h20 20 20 74851 70775 5 1097558 96498 141325 = true := by
  decide +kernel

private theorem partL728k20h20_30 : entry false policyL728k20h20 20 20 70775 64885 5 1067344 96498 141325 = true := by
  decide +kernel

private theorem partL728k20h20_31 : entry false policyL728k20h20 20 20 64885 56395 5 1022102 96498 141325 = true := by
  decide +kernel

private theorem partL728k20h20_32 : entry false policyL728k20h20 20 20 56395 42095 5 953106 96498 141325 = true := by
  decide +kernel

private theorem chainL728k20h20_33 : ChainAt false policyL728k20h20 20 20 42095 96498 141325 :=
  ChainAt.close (by decide +kernel : min 141325 (Maple.exteriorCost 42095) < 96498)

private theorem partL728k20h20_34 : entry false policyL728k20h20 20 20 84413 82595 5 1165359 141325 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_35 : entry false policyL728k20h20 20 20 82595 81154 5 1152775 141325 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_36 : entry false policyL728k20h20 20 20 81154 79908 5 1142702 141325 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_37 : entry false policyL728k20h20 20 20 79908 78019 5 1133922 141325 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_38 : entry false policyL728k20h20 20 20 78019 75121 5 1120476 141325 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_39 : entry false policyL728k20h20 20 20 75121 70253 5 1099530 141325 1000000 = true := by
  decide +kernel

private theorem partL728k20h20_40 : entry false policyL728k20h20 20 20 70253 61316 5 1063412 141325 1000000 = true := by
  decide +kernel

private theorem chainL728k20h20_41 : ChainAt false policyL728k20h20 20 20 61316 141325 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 61316) < 141325)

private theorem chainL728k20h20_24 : ChainAt false policyL728k20h20 20 20 84413 96498 1000000 :=
  ChainAt.split (mid:=141325) (ChainAt.cons partL728k20h20_25 (ChainAt.cons partL728k20h20_26 (ChainAt.cons partL728k20h20_27 (ChainAt.cons partL728k20h20_28 (ChainAt.cons partL728k20h20_29 (ChainAt.cons partL728k20h20_30 (ChainAt.cons partL728k20h20_31 (ChainAt.cons partL728k20h20_32 (chainL728k20h20_33))))))))) (ChainAt.cons partL728k20h20_34 (ChainAt.cons partL728k20h20_35 (ChainAt.cons partL728k20h20_36 (ChainAt.cons partL728k20h20_37 (ChainAt.cons partL728k20h20_38 (ChainAt.cons partL728k20h20_39 (ChainAt.cons partL728k20h20_40 (chainL728k20h20_41))))))))

private theorem chainL728k20h20_21 : ChainAt false policyL728k20h20 20 20 85965 96498 1000000 :=
  ChainAt.cons partL728k20h20_21 (ChainAt.cons partL728k20h20_22 (ChainAt.cons partL728k20h20_23 (chainL728k20h20_24)))

private theorem chainL728k20h20_11 : ChainAt false policyL728k20h20 20 20 87186 0 1000000 :=
  ChainAt.split (mid:=96498) (ChainAt.cons partL728k20h20_12 (chainL728k20h20_13)) (ChainAt.cons partL728k20h20_20 (chainL728k20h20_21))

private theorem coverL728k20h20 : Covers false policyL728k20h20 20 20 :=
  ChainAt.cons partL728k20h20_0 (ChainAt.cons partL728k20h20_1 (ChainAt.cons partL728k20h20_2 (ChainAt.cons partL728k20h20_3 (ChainAt.cons partL728k20h20_4 (ChainAt.cons partL728k20h20_5 (ChainAt.cons partL728k20h20_6 (ChainAt.cons partL728k20h20_7 (ChainAt.cons partL728k20h20_8 (ChainAt.cons partL728k20h20_9 (ChainAt.cons partL728k20h20_10 (chainL728k20h20_11)))))))))))

theorem rangeL728k20h20 : Section 728 739 20 20 :=
  section_of (p:=9326) (u:=102251) (P:=49489) coverL728k20h20 tollL728k20h20 gainL728k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
