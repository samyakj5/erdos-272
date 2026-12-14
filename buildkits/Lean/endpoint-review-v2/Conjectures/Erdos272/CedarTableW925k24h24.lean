module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 925 to 937, witness sizes 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW925k24h24 : Mid.Policy := ⟨925, 937, 8, 5, 8179, 98860, false⟩

private theorem gainW925k24h24 : WorstPoint.Gram.checkGain false 24 53401 925 13 = true := by
  decide +kernel

private theorem tollW925k24h24 : WorstPoint.hitToll policyW925k24h24 24 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW925k24h24_0 : entry false policyW925k24h24 24 24 254000 147407 5 999 = true := by
  decide +kernel

private theorem partW925k24h24_1 : entry false policyW925k24h24 24 24 147407 128142 6 999 = true := by
  decide +kernel

private theorem partW925k24h24_2 : entry false policyW925k24h24 24 24 128142 124947 6 999 = true := by
  decide +kernel

private theorem partW925k24h24_3 : entry false policyW925k24h24 24 24 124947 117427 6 999 = true := by
  decide +kernel

private theorem partW925k24h24_4 : entry false policyW925k24h24 24 24 117427 109698 6 0 = true := by
  decide +kernel

private theorem partW925k24h24_5 : entry false policyW925k24h24 24 24 109698 90970 6 0 = true := by
  decide +kernel

private theorem partW925k24h24_6 : entry false policyW925k24h24 24 24 90970 69168 6 0 = true := by
  decide +kernel

private theorem partW925k24h24_7 : entry false policyW925k24h24 24 24 69168 43242 5 0 = true := by
  decide +kernel

private theorem partW925k24h24_8 : entry false policyW925k24h24 24 24 43242 9167 5 0 = true := by
  decide +kernel

private theorem partW925k24h24_9 : entry false policyW925k24h24 24 24 9167 0 2 0 = true := by
  decide +kernel

private theorem coverW925k24h24 : Covers false policyW925k24h24 24 24 :=
  ChainAt.cons partW925k24h24_0 (ChainAt.cons partW925k24h24_1 (ChainAt.cons partW925k24h24_2 (ChainAt.cons partW925k24h24_3 (ChainAt.cons partW925k24h24_4 (ChainAt.cons partW925k24h24_5 (ChainAt.cons partW925k24h24_6 (ChainAt.cons partW925k24h24_7 (ChainAt.cons partW925k24h24_8 (ChainAt.endAt partW925k24h24_9)))))))))

theorem rangeW925k24h24 : Section false 925 937 24 24 :=
  section_of (p:=8179) (u:=98860) (P:=53401) coverW925k24h24 tollW925k24h24 gainW925k24h24
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
