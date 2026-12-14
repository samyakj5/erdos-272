module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 916 to 918, witness sizes 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW916k24h24 : Mid.Policy := ⟨916, 918, 8, 5, 8211, 99340, false⟩

private theorem gainW916k24h24 : WorstPoint.Gram.checkGain false 24 54186 916 3 = true := by
  decide +kernel

private theorem tollW916k24h24 : WorstPoint.hitToll policyW916k24h24 24 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW916k24h24_0 : entry false policyW916k24h24 24 24 254000 148259 5 999 = true := by
  decide +kernel

private theorem partW916k24h24_1 : entry false policyW916k24h24 24 24 148259 127848 6 999 = true := by
  decide +kernel

private theorem partW916k24h24_2 : entry false policyW916k24h24 24 24 127848 125412 6 999 = true := by
  decide +kernel

private theorem partW916k24h24_3 : entry false policyW916k24h24 24 24 125412 123981 6 999 = true := by
  decide +kernel

private theorem partW916k24h24_4 : entry false policyW916k24h24 24 24 123981 115844 6 999 = true := by
  decide +kernel

private theorem partW916k24h24_5 : entry false policyW916k24h24 24 24 115844 104943 6 0 = true := by
  decide +kernel

private theorem partW916k24h24_6 : entry false policyW916k24h24 24 24 104943 83139 6 0 = true := by
  decide +kernel

private theorem partW916k24h24_7 : entry false policyW916k24h24 24 24 83139 58128 6 0 = true := by
  decide +kernel

private theorem partW916k24h24_8 : entry false policyW916k24h24 24 24 58128 27484 5 0 = true := by
  decide +kernel

private theorem partW916k24h24_9 : entry false policyW916k24h24 24 24 27484 0 3 0 = true := by
  decide +kernel

private theorem coverW916k24h24 : Covers false policyW916k24h24 24 24 :=
  ChainAt.cons partW916k24h24_0 (ChainAt.cons partW916k24h24_1 (ChainAt.cons partW916k24h24_2 (ChainAt.cons partW916k24h24_3 (ChainAt.cons partW916k24h24_4 (ChainAt.cons partW916k24h24_5 (ChainAt.cons partW916k24h24_6 (ChainAt.cons partW916k24h24_7 (ChainAt.cons partW916k24h24_8 (ChainAt.endAt partW916k24h24_9)))))))))

theorem rangeW916k24h24 : Section false 916 918 24 24 :=
  section_of (p:=8211) (u:=99340) (P:=54186) coverW916k24h24 tollW916k24h24 gainW916k24h24
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
