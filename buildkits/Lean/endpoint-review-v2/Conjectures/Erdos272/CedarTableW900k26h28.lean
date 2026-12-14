module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 999, witness sizes 26 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW900k26h28 : Mid.Policy := ⟨900, 999, 8, 5, 9322, 98605, false⟩

private theorem gainW900k26h28 : WorstPoint.Gram.checkGain false 26 55572 900 100 = true := by
  decide +kernel

private theorem tollW900k26h28 : WorstPoint.hitToll policyW900k26h28 28 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW900k26h28_0 : entry false policyW900k26h28 26 28 254000 169680 6 0 = true := by
  decide +kernel

private theorem partW900k26h28_1 : entry false policyW900k26h28 26 28 169680 155262 6 0 = true := by
  decide +kernel

private theorem partW900k26h28_2 : entry false policyW900k26h28 26 28 155262 144691 6 0 = true := by
  decide +kernel

private theorem partW900k26h28_3 : entry false policyW900k26h28 26 28 144691 136448 6 0 = true := by
  decide +kernel

private theorem partW900k26h28_4 : entry false policyW900k26h28 26 28 136448 130093 6 0 = true := by
  decide +kernel

private theorem partW900k26h28_5 : entry false policyW900k26h28 26 28 130093 125035 6 0 = true := by
  decide +kernel

private theorem partW900k26h28_6 : entry false policyW900k26h28 26 28 125035 120836 6 0 = true := by
  decide +kernel

private theorem partW900k26h28_7 : entry false policyW900k26h28 26 28 120836 108134 6 0 = true := by
  decide +kernel

private theorem partW900k26h28_8 : entry false policyW900k26h28 26 28 108134 82073 6 0 = true := by
  decide +kernel

private theorem partW900k26h28_9 : entry false policyW900k26h28 26 28 82073 53417 6 0 = true := by
  decide +kernel

private theorem partW900k26h28_10 : entry false policyW900k26h28 26 28 53417 19585 5 0 = true := by
  decide +kernel

private theorem partW900k26h28_11 : entry false policyW900k26h28 26 28 19585 0 2 0 = true := by
  decide +kernel

private theorem coverW900k26h28 : Covers false policyW900k26h28 26 28 :=
  ChainAt.cons partW900k26h28_0 (ChainAt.cons partW900k26h28_1 (ChainAt.cons partW900k26h28_2 (ChainAt.cons partW900k26h28_3 (ChainAt.cons partW900k26h28_4 (ChainAt.cons partW900k26h28_5 (ChainAt.cons partW900k26h28_6 (ChainAt.cons partW900k26h28_7 (ChainAt.cons partW900k26h28_8 (ChainAt.cons partW900k26h28_9 (ChainAt.cons partW900k26h28_10 (ChainAt.endAt partW900k26h28_11)))))))))))

theorem rangeW900k26h28 : Section false 900 999 26 28 :=
  section_of (p:=9322) (u:=98605) (P:=55572) coverW900k26h28 tollW900k26h28 gainW900k26h28
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
