module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 924, witness sizes 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW900k22h22 : Mid.Policy := ⟨900, 924, 8, 5, 8039, 97912, false⟩

private theorem gainW900k22h22 : WorstPoint.Gram.checkGain false 22 49230 900 25 = true := by
  decide +kernel

private theorem tollW900k22h22 : WorstPoint.hitToll policyW900k22h22 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW900k22h22_0 : entry false policyW900k22h22 22 22 254000 144623 5 999 = true := by
  decide +kernel

private theorem partW900k22h22_1 : entry false policyW900k22h22 22 22 144623 125858 5 999 = true := by
  decide +kernel

private theorem partW900k22h22_2 : entry false policyW900k22h22 22 22 125858 122704 5 999 = true := by
  decide +kernel

private theorem partW900k22h22_3 : entry false policyW900k22h22 22 22 122704 113226 5 999 = true := by
  decide +kernel

private theorem partW900k22h22_4 : entry false policyW900k22h22 22 22 113226 106242 5 999 = true := by
  decide +kernel

private theorem partW900k22h22_5 : entry false policyW900k22h22 22 22 106242 89404 5 999 = true := by
  decide +kernel

private theorem partW900k22h22_6 : entry false policyW900k22h22 22 22 89404 80908 6 999 = true := by
  decide +kernel

private theorem partW900k22h22_7 : entry false policyW900k22h22 22 22 80908 76051 6 999 = true := by
  decide +kernel

private theorem partW900k22h22_8 : entry false policyW900k22h22 22 22 76051 71027 5 0 = true := by
  decide +kernel

private theorem partW900k22h22_9 : entry false policyW900k22h22 22 22 71027 64027 5 0 = true := by
  decide +kernel

private theorem partW900k22h22_10 : entry false policyW900k22h22 22 22 64027 54085 5 0 = true := by
  decide +kernel

private theorem partW900k22h22_11 : entry false policyW900k22h22 22 22 54085 39798 5 0 = true := by
  decide +kernel

private theorem partW900k22h22_12 : entry false policyW900k22h22 22 22 39798 18064 5 0 = true := by
  decide +kernel

private theorem partW900k22h22_13 : entry false policyW900k22h22 22 22 18064 0 3 0 = true := by
  decide +kernel

private theorem coverW900k22h22 : Covers false policyW900k22h22 22 22 :=
  ChainAt.cons partW900k22h22_0 (ChainAt.cons partW900k22h22_1 (ChainAt.cons partW900k22h22_2 (ChainAt.cons partW900k22h22_3 (ChainAt.cons partW900k22h22_4 (ChainAt.cons partW900k22h22_5 (ChainAt.cons partW900k22h22_6 (ChainAt.cons partW900k22h22_7 (ChainAt.cons partW900k22h22_8 (ChainAt.cons partW900k22h22_9 (ChainAt.cons partW900k22h22_10 (ChainAt.cons partW900k22h22_11 (ChainAt.cons partW900k22h22_12 (ChainAt.endAt partW900k22h22_13)))))))))))))

theorem rangeW900k22h22 : Section false 900 924 22 22 :=
  section_of (p:=8039) (u:=97912) (P:=49230) coverW900k22h22 tollW900k22h22 gainW900k22h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
