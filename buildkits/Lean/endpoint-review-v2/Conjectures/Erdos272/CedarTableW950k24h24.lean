module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 950 to 974, witness sizes 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW950k24h24 : Mid.Policy := ⟨950, 974, 8, 5, 7998, 98458, false⟩

private theorem gainW950k24h24 : WorstPoint.Gram.checkGain false 24 53737 950 25 = true := by
  decide +kernel

private theorem tollW950k24h24 : WorstPoint.hitToll policyW950k24h24 24 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW950k24h24_0 : entry false policyW950k24h24 24 24 254000 144252 5 999 = true := by
  decide +kernel

private theorem partW950k24h24_1 : entry false policyW950k24h24 24 24 144252 126162 6 999 = true := by
  decide +kernel

private theorem partW950k24h24_2 : entry false policyW950k24h24 24 24 126162 123157 6 999 = true := by
  decide +kernel

private theorem partW950k24h24_3 : entry false policyW950k24h24 24 24 123157 113910 6 999 = true := by
  decide +kernel

private theorem partW950k24h24_4 : entry false policyW950k24h24 24 24 113910 107187 6 999 = true := by
  decide +kernel

private theorem partW950k24h24_5 : entry false policyW950k24h24 24 24 107187 90450 6 999 = true := by
  decide +kernel

private theorem partW950k24h24_6 : entry false policyW950k24h24 24 24 90450 71139 6 0 = true := by
  decide +kernel

private theorem partW950k24h24_7 : entry false policyW950k24h24 24 24 71139 47930 6 0 = true := by
  decide +kernel

private theorem partW950k24h24_8 : entry false policyW950k24h24 24 24 47930 17752 5 0 = true := by
  decide +kernel

private theorem partW950k24h24_9 : entry false policyW950k24h24 24 24 17752 0 2 0 = true := by
  decide +kernel

private theorem coverW950k24h24 : Covers false policyW950k24h24 24 24 :=
  ChainAt.cons partW950k24h24_0 (ChainAt.cons partW950k24h24_1 (ChainAt.cons partW950k24h24_2 (ChainAt.cons partW950k24h24_3 (ChainAt.cons partW950k24h24_4 (ChainAt.cons partW950k24h24_5 (ChainAt.cons partW950k24h24_6 (ChainAt.cons partW950k24h24_7 (ChainAt.cons partW950k24h24_8 (ChainAt.endAt partW950k24h24_9)))))))))

theorem rangeW950k24h24 : Section false 950 974 24 24 :=
  section_of (p:=7998) (u:=98458) (P:=53737) coverW950k24h24 tollW950k24h24 gainW950k24h24
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
