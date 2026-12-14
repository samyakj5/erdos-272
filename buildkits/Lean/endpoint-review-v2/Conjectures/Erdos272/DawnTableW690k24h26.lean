module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 24 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW690k24h26 : Mid.Policy := ⟨690, 739, 8, 5, 11573, 100579, false⟩

private theorem gainW690k24h26 : WorstPoint.Gram.checkGain false 24 48298 690 50 = true := by
  decide +kernel

private theorem tollW690k24h26 : WorstPoint.hitToll policyW690k24h26 26 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW690k24h26_0 : entry false policyW690k24h26 24 26 254000 170977 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW690k24h26_1 : entry false policyW690k24h26 24 26 170977 154934 6 1657176 0 1000000 = true := by
  decide +kernel

private theorem partW690k24h26_2 : entry false policyW690k24h26 24 26 154934 140141 6 1577668 0 1000000 = true := by
  decide +kernel

private theorem partW690k24h26_3 : entry false policyW690k24h26 24 26 140141 125706 5 1500618 0 1000000 = true := by
  decide +kernel

private theorem partW690k24h26_4 : entry false policyW690k24h26 24 26 125706 110925 5 1421402 0 1000000 = true := by
  decide +kernel

private theorem partW690k24h26_5 : entry false policyW690k24h26 24 26 110925 87133 5 1335418 0 1000000 = true := by
  decide +kernel

private theorem partW690k24h26_6 : entry false policyW690k24h26 24 26 87133 57170 5 1183932 0 1000000 = true := by
  decide +kernel

private theorem partW690k24h26_7 : entry false policyW690k24h26 24 26 57170 21229 5 959610 0 1000000 = true := by
  decide +kernel

private theorem partW690k24h26_8 : entry false policyW690k24h26 24 26 21229 0 2 586008 0 1000000 = true := by
  decide +kernel

private theorem coverW690k24h26 : Covers false policyW690k24h26 24 26 :=
  ChainAt.cons partW690k24h26_0 (ChainAt.cons partW690k24h26_1 (ChainAt.cons partW690k24h26_2 (ChainAt.cons partW690k24h26_3 (ChainAt.cons partW690k24h26_4 (ChainAt.cons partW690k24h26_5 (ChainAt.cons partW690k24h26_6 (ChainAt.cons partW690k24h26_7 (ChainAt.endAt partW690k24h26_8))))))))

theorem rangeW690k24h26 : Section false 690 739 24 26 :=
  section_of (p:=11573) (u:=100579) (P:=48298) coverW690k24h26 tollW690k24h26 gainW690k24h26
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
