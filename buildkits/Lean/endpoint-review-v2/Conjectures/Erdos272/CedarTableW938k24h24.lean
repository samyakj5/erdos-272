module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 938 to 949, witness sizes 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW938k24h24 : Mid.Policy := ⟨938, 949, 8, 5, 8057, 98878, false⟩

private theorem gainW938k24h24 : WorstPoint.Gram.checkGain false 24 54087 938 12 = true := by
  decide +kernel

private theorem tollW938k24h24 : WorstPoint.hitToll policyW938k24h24 24 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW938k24h24_0 : entry false policyW938k24h24 24 24 254000 145514 5 999 = true := by
  decide +kernel

private theorem partW938k24h24_1 : entry false policyW938k24h24 24 24 145514 125718 6 999 = true := by
  decide +kernel

private theorem partW938k24h24_2 : entry false policyW938k24h24 24 24 125718 122447 6 999 = true := by
  decide +kernel

private theorem partW938k24h24_3 : entry false policyW938k24h24 24 24 122447 113093 6 999 = true := by
  decide +kernel

private theorem partW938k24h24_4 : entry false policyW938k24h24 24 24 113093 104367 6 0 = true := by
  decide +kernel

private theorem partW938k24h24_5 : entry false policyW938k24h24 24 24 104367 84830 6 0 = true := by
  decide +kernel

private theorem partW938k24h24_6 : entry false policyW938k24h24 24 24 84830 62108 6 0 = true := by
  decide +kernel

private theorem partW938k24h24_7 : entry false policyW938k24h24 24 24 62108 34510 5 0 = true := by
  decide +kernel

private theorem partW938k24h24_8 : entry false policyW938k24h24 24 24 34510 0 4 0 = true := by
  decide +kernel

private theorem coverW938k24h24 : Covers false policyW938k24h24 24 24 :=
  ChainAt.cons partW938k24h24_0 (ChainAt.cons partW938k24h24_1 (ChainAt.cons partW938k24h24_2 (ChainAt.cons partW938k24h24_3 (ChainAt.cons partW938k24h24_4 (ChainAt.cons partW938k24h24_5 (ChainAt.cons partW938k24h24_6 (ChainAt.cons partW938k24h24_7 (ChainAt.endAt partW938k24h24_8))))))))

theorem rangeW938k24h24 : Section false 938 949 24 24 :=
  section_of (p:=8057) (u:=98878) (P:=54087) coverW938k24h24 tollW938k24h24 gainW938k24h24
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
