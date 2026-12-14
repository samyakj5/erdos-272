module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 904 to 906, witness sizes 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW904k24h24 : Mid.Policy := ⟨904, 906, 8, 5, 8321, 99306, false⟩

private theorem gainW904k24h24 : WorstPoint.Gram.checkGain false 24 53424 904 3 = true := by
  decide +kernel

private theorem tollW904k24h24 : WorstPoint.hitToll policyW904k24h24 24 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW904k24h24_0 : entry false policyW904k24h24 24 24 254000 150112 5 999 = true := by
  decide +kernel

private theorem partW904k24h24_1 : entry false policyW904k24h24 24 24 150112 130095 6 999 = true := by
  decide +kernel

private theorem partW904k24h24_2 : entry false policyW904k24h24 24 24 130095 126908 6 999 = true := by
  decide +kernel

private theorem partW904k24h24_3 : entry false policyW904k24h24 24 24 126908 126207 6 0 = true := by
  decide +kernel

private theorem partW904k24h24_4 : entry false policyW904k24h24 24 24 126207 125560 6 0 = true := by
  decide +kernel

private theorem partW904k24h24_5 : entry false policyW904k24h24 24 24 125560 125068 6 0 = true := by
  decide +kernel

private theorem partW904k24h24_6 : entry false policyW904k24h24 24 24 125068 124534 6 0 = true := by
  decide +kernel

private theorem partW904k24h24_7 : entry false policyW904k24h24 24 24 124534 116981 6 0 = true := by
  decide +kernel

private theorem partW904k24h24_8 : entry false policyW904k24h24 24 24 116981 106223 6 0 = true := by
  decide +kernel

private theorem partW904k24h24_9 : entry false policyW904k24h24 24 24 106223 84357 6 0 = true := by
  decide +kernel

private theorem partW904k24h24_10 : entry false policyW904k24h24 24 24 84357 59363 6 0 = true := by
  decide +kernel

private theorem partW904k24h24_11 : entry false policyW904k24h24 24 24 59363 29049 5 0 = true := by
  decide +kernel

private theorem partW904k24h24_12 : entry false policyW904k24h24 24 24 29049 0 3 0 = true := by
  decide +kernel

private theorem coverW904k24h24 : Covers false policyW904k24h24 24 24 :=
  ChainAt.cons partW904k24h24_0 (ChainAt.cons partW904k24h24_1 (ChainAt.cons partW904k24h24_2 (ChainAt.cons partW904k24h24_3 (ChainAt.cons partW904k24h24_4 (ChainAt.cons partW904k24h24_5 (ChainAt.cons partW904k24h24_6 (ChainAt.cons partW904k24h24_7 (ChainAt.cons partW904k24h24_8 (ChainAt.cons partW904k24h24_9 (ChainAt.cons partW904k24h24_10 (ChainAt.cons partW904k24h24_11 (ChainAt.endAt partW904k24h24_12))))))))))))

theorem rangeW904k24h24 : Section false 904 906 24 24 :=
  section_of (p:=8321) (u:=99306) (P:=53424) coverW904k24h24 tollW904k24h24 gainW904k24h24
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
