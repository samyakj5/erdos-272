module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 647 to 660, witness sizes 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW647k22h22 : Mid.Policy := ⟨647, 660, 8, 5, 11079, 100937, false⟩

private theorem gainW647k22h22 : WorstPoint.Gram.checkGain false 22 44636 647 14 = true := by
  decide +kernel

private theorem tollW647k22h22 : WorstPoint.hitToll policyW647k22h22 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW647k22h22_0 : entry false policyW647k22h22 22 22 254000 175179 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW647k22h22_1 : entry false policyW647k22h22 22 22 175179 169892 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW647k22h22_2 : entry false policyW647k22h22 22 22 169892 167139 5 1651921 0 1000000 = true := by
  decide +kernel

private theorem partW647k22h22_3 : entry false policyW647k22h22 22 22 167139 166050 5 1638507 0 1000000 = true := by
  decide +kernel

private theorem partW647k22h22_4 : entry false policyW647k22h22 22 22 166050 165596 5 1633171 0 1000000 = true := by
  decide +kernel

private theorem partW647k22h22_6 : entry false policyW647k22h22 22 22 165596 156039 6 1630941 0 209477 = true := by
  decide +kernel

private theorem partW647k22h22_7 : entry false policyW647k22h22 22 22 156039 146099 5 1583272 0 209477 = true := by
  decide +kernel

private theorem partW647k22h22_8 : entry false policyW647k22h22 22 22 146099 135535 5 1532116 0 209477 = true := by
  decide +kernel

private theorem partW647k22h22_9 : entry false policyW647k22h22 22 22 135535 124146 5 1475804 0 209477 = true := by
  decide +kernel

private theorem partW647k22h22_10 : entry false policyW647k22h22 22 22 124146 107288 5 1412576 0 209477 = true := by
  decide +kernel

private theorem partW647k22h22_11 : entry false policyW647k22h22 22 22 107288 85247 5 1313394 0 209477 = true := by
  decide +kernel

private theorem partW647k22h22_12 : entry false policyW647k22h22 22 22 85247 60026 5 1171084 0 209477 = true := by
  decide +kernel

private theorem partW647k22h22_13 : entry false policyW647k22h22 22 22 60026 27740 5 983210 0 209477 = true := by
  decide +kernel

private theorem partW647k22h22_14 : entry false policyW647k22h22 22 22 27740 0 3 669414 0 209477 = true := by
  decide +kernel

private theorem chainW647k22h22_13 : ChainAt false policyW647k22h22 22 22 60026 0 209477 :=
  ChainAt.cons partW647k22h22_13 (ChainAt.endAt partW647k22h22_14)

private theorem partW647k22h22_15 : entry false policyW647k22h22 22 22 165596 159914 5 1494183 209477 1000000 = true := by
  decide +kernel

private theorem partW647k22h22_16 : entry false policyW647k22h22 22 22 159914 152597 5 1450906 209477 1000000 = true := by
  decide +kernel

private theorem partW647k22h22_17 : entry false policyW647k22h22 22 22 152597 143002 5 1392340 209477 1000000 = true := by
  decide +kernel

private theorem partW647k22h22_18 : entry false policyW647k22h22 22 22 143002 130331 5 1309702 209477 1000000 = true := by
  decide +kernel

private theorem partW647k22h22_19 : entry false policyW647k22h22 22 22 130331 113342 5 1187010 209477 1000000 = true := by
  decide +kernel

private theorem partW647k22h22_20 : entry false policyW647k22h22 22 22 113342 89196 5 981778 209477 1000000 = true := by
  decide +kernel

private theorem chainW647k22h22_21 : ChainAt false policyW647k22h22 22 22 89196 209477 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 89196) < 209477)

private theorem chainW647k22h22_5 : ChainAt false policyW647k22h22 22 22 165596 0 1000000 :=
  ChainAt.split (mid:=209477) (ChainAt.cons partW647k22h22_6 (ChainAt.cons partW647k22h22_7 (ChainAt.cons partW647k22h22_8 (ChainAt.cons partW647k22h22_9 (ChainAt.cons partW647k22h22_10 (ChainAt.cons partW647k22h22_11 (ChainAt.cons partW647k22h22_12 (chainW647k22h22_13)))))))) (ChainAt.cons partW647k22h22_15 (ChainAt.cons partW647k22h22_16 (ChainAt.cons partW647k22h22_17 (ChainAt.cons partW647k22h22_18 (ChainAt.cons partW647k22h22_19 (ChainAt.cons partW647k22h22_20 (chainW647k22h22_21)))))))

private theorem coverW647k22h22 : Covers false policyW647k22h22 22 22 :=
  ChainAt.cons partW647k22h22_0 (ChainAt.cons partW647k22h22_1 (ChainAt.cons partW647k22h22_2 (ChainAt.cons partW647k22h22_3 (ChainAt.cons partW647k22h22_4 (chainW647k22h22_5)))))

theorem rangeW647k22h22 : Section false 647 660 22 22 :=
  section_of (p:=11079) (u:=100937) (P:=44636) coverW647k22h22 tollW647k22h22 gainW647k22h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
