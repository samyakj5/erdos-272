module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 919 to 924, witness sizes 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW919k24h24 : Mid.Policy := ⟨919, 924, 8, 5, 8196, 99150, false⟩

private theorem gainW919k24h24 : WorstPoint.Gram.checkGain false 24 53805 919 6 = true := by
  decide +kernel

private theorem tollW919k24h24 : WorstPoint.hitToll policyW919k24h24 24 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW919k24h24_0 : entry false policyW919k24h24 24 24 254000 148002 5 999 = true := by
  decide +kernel

private theorem partW919k24h24_1 : entry false policyW919k24h24 24 24 148002 128234 6 999 = true := by
  decide +kernel

private theorem partW919k24h24_2 : entry false policyW919k24h24 24 24 128234 124971 6 999 = true := by
  decide +kernel

private theorem partW919k24h24_3 : entry false policyW919k24h24 24 24 124971 124373 6 999 = true := by
  decide +kernel

private theorem partW919k24h24_4 : entry false policyW919k24h24 24 24 124373 116534 6 999 = true := by
  decide +kernel

private theorem partW919k24h24_5 : entry false policyW919k24h24 24 24 116534 106842 6 0 = true := by
  decide +kernel

private theorem partW919k24h24_6 : entry false policyW919k24h24 24 24 106842 86192 6 0 = true := by
  decide +kernel

private theorem partW919k24h24_7 : entry false policyW919k24h24 24 24 86192 62377 6 0 = true := by
  decide +kernel

private theorem partW919k24h24_8 : entry false policyW919k24h24 24 24 62377 33620 5 0 = true := by
  decide +kernel

private theorem partW919k24h24_9 : entry false policyW919k24h24 24 24 33620 0 4 0 = true := by
  decide +kernel

private theorem coverW919k24h24 : Covers false policyW919k24h24 24 24 :=
  ChainAt.cons partW919k24h24_0 (ChainAt.cons partW919k24h24_1 (ChainAt.cons partW919k24h24_2 (ChainAt.cons partW919k24h24_3 (ChainAt.cons partW919k24h24_4 (ChainAt.cons partW919k24h24_5 (ChainAt.cons partW919k24h24_6 (ChainAt.cons partW919k24h24_7 (ChainAt.cons partW919k24h24_8 (ChainAt.endAt partW919k24h24_9)))))))))

theorem rangeW919k24h24 : Section false 919 924 24 24 :=
  section_of (p:=8196) (u:=99150) (P:=53805) coverW919k24h24 tollW919k24h24 gainW919k24h24
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
