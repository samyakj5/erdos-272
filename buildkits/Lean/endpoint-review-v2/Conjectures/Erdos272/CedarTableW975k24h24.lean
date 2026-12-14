module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 975 to 999, witness sizes 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW975k24h24 : Mid.Policy := ⟨975, 999, 8, 5, 7790, 98332, false⟩

private theorem gainW975k24h24 : WorstPoint.Gram.checkGain false 24 54481 975 25 = true := by
  decide +kernel

private theorem tollW975k24h24 : WorstPoint.hitToll policyW975k24h24 24 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW975k24h24_0 : entry false policyW975k24h24 24 24 254000 141014 5 999 = true := by
  decide +kernel

private theorem partW975k24h24_1 : entry false policyW975k24h24 24 24 141014 121623 5 999 = true := by
  decide +kernel

private theorem partW975k24h24_2 : entry false policyW975k24h24 24 24 121623 109401 6 999 = true := by
  decide +kernel

private theorem partW975k24h24_3 : entry false policyW975k24h24 24 24 109401 87796 6 999 = true := by
  decide +kernel

private theorem partW975k24h24_4 : entry false policyW975k24h24 24 24 87796 68527 6 0 = true := by
  decide +kernel

private theorem partW975k24h24_5 : entry false policyW975k24h24 24 24 68527 45182 6 0 = true := by
  decide +kernel

private theorem partW975k24h24_6 : entry false policyW975k24h24 24 24 45182 14363 5 0 = true := by
  decide +kernel

private theorem partW975k24h24_7 : entry false policyW975k24h24 24 24 14363 0 2 0 = true := by
  decide +kernel

private theorem coverW975k24h24 : Covers false policyW975k24h24 24 24 :=
  ChainAt.cons partW975k24h24_0 (ChainAt.cons partW975k24h24_1 (ChainAt.cons partW975k24h24_2 (ChainAt.cons partW975k24h24_3 (ChainAt.cons partW975k24h24_4 (ChainAt.cons partW975k24h24_5 (ChainAt.cons partW975k24h24_6 (ChainAt.endAt partW975k24h24_7)))))))

theorem rangeW975k24h24 : Section false 975 999 24 24 :=
  section_of (p:=7790) (u:=98332) (P:=54481) coverW975k24h24 tollW975k24h24 gainW975k24h24
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
