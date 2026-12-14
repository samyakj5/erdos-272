module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 913 to 915, witness sizes 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW913k24h24 : Mid.Policy := ⟨913, 915, 8, 5, 8244, 99083, false⟩

private theorem gainW913k24h24 : WorstPoint.Gram.checkGain false 24 53086 913 3 = true := by
  decide +kernel

private theorem tollW913k24h24 : WorstPoint.hitToll policyW913k24h24 24 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW913k24h24_0 : entry false policyW913k24h24 24 24 254000 148966 5 999 = true := by
  decide +kernel

private theorem partW913k24h24_1 : entry false policyW913k24h24 24 24 148966 128416 6 999 = true := by
  decide +kernel

private theorem partW913k24h24_2 : entry false policyW913k24h24 24 24 128416 125150 6 999 = true := by
  decide +kernel

private theorem partW913k24h24_3 : entry false policyW913k24h24 24 24 125150 124462 6 999 = true := by
  decide +kernel

private theorem partW913k24h24_4 : entry false policyW913k24h24 24 24 124462 116781 6 999 = true := by
  decide +kernel

private theorem partW913k24h24_5 : entry false policyW913k24h24 24 24 116781 106288 6 0 = true := by
  decide +kernel

private theorem partW913k24h24_6 : entry false policyW913k24h24 24 24 106288 84769 6 0 = true := by
  decide +kernel

private theorem partW913k24h24_7 : entry false policyW913k24h24 24 24 84769 60145 6 0 = true := by
  decide +kernel

private theorem partW913k24h24_8 : entry false policyW913k24h24 24 24 60145 30270 5 0 = true := by
  decide +kernel

private theorem partW913k24h24_9 : entry false policyW913k24h24 24 24 30270 0 3 0 = true := by
  decide +kernel

private theorem coverW913k24h24 : Covers false policyW913k24h24 24 24 :=
  ChainAt.cons partW913k24h24_0 (ChainAt.cons partW913k24h24_1 (ChainAt.cons partW913k24h24_2 (ChainAt.cons partW913k24h24_3 (ChainAt.cons partW913k24h24_4 (ChainAt.cons partW913k24h24_5 (ChainAt.cons partW913k24h24_6 (ChainAt.cons partW913k24h24_7 (ChainAt.cons partW913k24h24_8 (ChainAt.endAt partW913k24h24_9)))))))))

theorem rangeW913k24h24 : Section false 913 915 24 24 :=
  section_of (p:=8244) (u:=99083) (P:=53086) coverW913k24h24 tollW913k24h24 gainW913k24h24
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
