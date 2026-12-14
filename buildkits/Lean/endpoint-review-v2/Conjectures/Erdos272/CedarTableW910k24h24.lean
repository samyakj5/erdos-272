module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 910 to 912, witness sizes 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW910k24h24 : Mid.Policy := ⟨910, 912, 8, 5, 8266, 99332, false⟩

private theorem gainW910k24h24 : WorstPoint.Gram.checkGain false 24 53836 910 3 = true := by
  decide +kernel

private theorem tollW910k24h24 : WorstPoint.hitToll policyW910k24h24 24 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW910k24h24_0 : entry false policyW910k24h24 24 24 254000 149170 5 999 = true := by
  decide +kernel

private theorem partW910k24h24_1 : entry false policyW910k24h24 24 24 149170 128848 6 999 = true := by
  decide +kernel

private theorem partW910k24h24_2 : entry false policyW910k24h24 24 24 128848 125593 6 999 = true := by
  decide +kernel

private theorem partW910k24h24_3 : entry false policyW910k24h24 24 24 125593 124915 6 999 = true := by
  decide +kernel

private theorem partW910k24h24_4 : entry false policyW910k24h24 24 24 124915 117857 6 0 = true := by
  decide +kernel

private theorem partW910k24h24_5 : entry false policyW910k24h24 24 24 117857 107490 6 0 = true := by
  decide +kernel

private theorem partW910k24h24_6 : entry false policyW910k24h24 24 24 107490 85867 6 0 = true := by
  decide +kernel

private theorem partW910k24h24_7 : entry false policyW910k24h24 24 24 85867 61132 6 0 = true := by
  decide +kernel

private theorem partW910k24h24_8 : entry false policyW910k24h24 24 24 61132 31329 5 0 = true := by
  decide +kernel

private theorem partW910k24h24_9 : entry false policyW910k24h24 24 24 31329 0 4 0 = true := by
  decide +kernel

private theorem coverW910k24h24 : Covers false policyW910k24h24 24 24 :=
  ChainAt.cons partW910k24h24_0 (ChainAt.cons partW910k24h24_1 (ChainAt.cons partW910k24h24_2 (ChainAt.cons partW910k24h24_3 (ChainAt.cons partW910k24h24_4 (ChainAt.cons partW910k24h24_5 (ChainAt.cons partW910k24h24_6 (ChainAt.cons partW910k24h24_7 (ChainAt.cons partW910k24h24_8 (ChainAt.endAt partW910k24h24_9)))))))))

theorem rangeW910k24h24 : Section false 910 912 24 24 :=
  section_of (p:=8266) (u:=99332) (P:=53836) coverW910k24h24 tollW910k24h24 gainW910k24h24
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
