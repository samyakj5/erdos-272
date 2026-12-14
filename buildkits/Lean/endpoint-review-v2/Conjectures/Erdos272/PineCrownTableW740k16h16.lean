module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW740k16h16 : Mid.Policy := ⟨740, 799, 8, 5, 8189, 95306, false⟩

private theorem gainW740k16h16 : WorstPoint.Gram.checkGain false 16 34943 740 60 = true := by
  decide +kernel

private theorem tollW740k16h16 : WorstPoint.hitToll policyW740k16h16 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW740k16h16_0 : entry false policyW740k16h16 16 16 254000 135618 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_1 : entry false policyW740k16h16 16 16 135618 111627 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_2 : entry false policyW740k16h16 16 16 111627 93390 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_3 : entry false policyW740k16h16 16 16 93390 82125 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_4 : entry false policyW740k16h16 16 16 82125 72053 4 1278391 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_5 : entry false policyW740k16h16 16 16 72053 63315 4 1092973 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_6 : entry false policyW740k16h16 16 16 63315 55933 4 1009539 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_7 : entry false policyW740k16h16 16 16 55933 49770 4 948809 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_8 : entry false policyW740k16h16 16 16 49770 44760 4 895169 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_9 : entry false policyW740k16h16 16 16 44760 40627 4 849065 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_10 : entry false policyW740k16h16 16 16 40627 37188 4 809047 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_11 : entry false policyW740k16h16 16 16 37188 34195 4 774169 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_12 : entry false policyW740k16h16 16 16 34195 31727 4 742477 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_13 : entry false policyW740k16h16 16 16 31727 29439 4 715285 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_14 : entry false policyW740k16h16 16 16 29439 27379 4 689113 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_15 : entry false policyW740k16h16 16 16 27379 25590 4 664667 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_16 : entry false policyW740k16h16 16 16 25590 24008 4 642677 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_17 : entry false policyW740k16h16 16 16 24008 22611 4 622583 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_18 : entry false policyW740k16h16 16 16 22611 21313 5 604281 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_19 : entry false policyW740k16h16 16 16 21313 19618 5 586761 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_20 : entry false policyW740k16h16 16 16 19618 17495 5 563059 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_21 : entry false policyW740k16h16 16 16 17495 11485 4 531876 0 1000000 = true := by
  decide +kernel

private theorem partW740k16h16_22 : entry false policyW740k16h16 16 16 11485 0 3 431474 0 1000000 = true := by
  decide +kernel

private theorem chainW740k16h16_13 : ChainAt false policyW740k16h16 16 16 31727 0 1000000 :=
  ChainAt.cons partW740k16h16_13 (ChainAt.cons partW740k16h16_14 (ChainAt.cons partW740k16h16_15 (ChainAt.cons partW740k16h16_16 (ChainAt.cons partW740k16h16_17 (ChainAt.cons partW740k16h16_18 (ChainAt.cons partW740k16h16_19 (ChainAt.cons partW740k16h16_20 (ChainAt.cons partW740k16h16_21 (ChainAt.endAt partW740k16h16_22)))))))))

private theorem coverW740k16h16 : Covers false policyW740k16h16 16 16 :=
  ChainAt.cons partW740k16h16_0 (ChainAt.cons partW740k16h16_1 (ChainAt.cons partW740k16h16_2 (ChainAt.cons partW740k16h16_3 (ChainAt.cons partW740k16h16_4 (ChainAt.cons partW740k16h16_5 (ChainAt.cons partW740k16h16_6 (ChainAt.cons partW740k16h16_7 (ChainAt.cons partW740k16h16_8 (ChainAt.cons partW740k16h16_9 (ChainAt.cons partW740k16h16_10 (ChainAt.cons partW740k16h16_11 (ChainAt.cons partW740k16h16_12 (chainW740k16h16_13)))))))))))))

theorem rangeW740k16h16 : Section false 740 799 16 16 :=
  section_of (p:=8189) (u:=95306) (P:=34943) coverW740k16h16 tollW740k16h16 gainW740k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
