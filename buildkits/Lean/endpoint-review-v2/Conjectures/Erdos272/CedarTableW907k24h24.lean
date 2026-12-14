module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 907 to 909, witness sizes 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW907k24h24 : Mid.Policy := ⟨907, 909, 8, 5, 8290, 99287, false⟩

private theorem gainW907k24h24 : WorstPoint.Gram.checkGain false 24 53513 907 3 = true := by
  decide +kernel

private theorem tollW907k24h24 : WorstPoint.hitToll policyW907k24h24 24 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW907k24h24_0 : entry false policyW907k24h24 24 24 254000 149671 5 999 = true := by
  decide +kernel

private theorem partW907k24h24_1 : entry false policyW907k24h24 24 24 149671 129256 6 999 = true := by
  decide +kernel

private theorem partW907k24h24_2 : entry false policyW907k24h24 24 24 129256 126019 6 999 = true := by
  decide +kernel

private theorem partW907k24h24_3 : entry false policyW907k24h24 24 24 126019 125237 6 0 = true := by
  decide +kernel

private theorem partW907k24h24_4 : entry false policyW907k24h24 24 24 125237 124608 6 0 = true := by
  decide +kernel

private theorem partW907k24h24_5 : entry false policyW907k24h24 24 24 124608 117060 6 0 = true := by
  decide +kernel

private theorem partW907k24h24_6 : entry false policyW907k24h24 24 24 117060 106191 6 0 = true := by
  decide +kernel

private theorem partW907k24h24_7 : entry false policyW907k24h24 24 24 106191 84290 6 0 = true := by
  decide +kernel

private theorem partW907k24h24_8 : entry false policyW907k24h24 24 24 84290 59244 6 0 = true := by
  decide +kernel

private theorem partW907k24h24_9 : entry false policyW907k24h24 24 24 59244 28878 5 0 = true := by
  decide +kernel

private theorem partW907k24h24_10 : entry false policyW907k24h24 24 24 28878 0 3 0 = true := by
  decide +kernel

private theorem coverW907k24h24 : Covers false policyW907k24h24 24 24 :=
  ChainAt.cons partW907k24h24_0 (ChainAt.cons partW907k24h24_1 (ChainAt.cons partW907k24h24_2 (ChainAt.cons partW907k24h24_3 (ChainAt.cons partW907k24h24_4 (ChainAt.cons partW907k24h24_5 (ChainAt.cons partW907k24h24_6 (ChainAt.cons partW907k24h24_7 (ChainAt.cons partW907k24h24_8 (ChainAt.cons partW907k24h24_9 (ChainAt.endAt partW907k24h24_10))))))))))

theorem rangeW907k24h24 : Section false 907 909 24 24 :=
  section_of (p:=8290) (u:=99287) (P:=53513) coverW907k24h24 tollW907k24h24 gainW907k24h24
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
