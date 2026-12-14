module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 912, witness sizes 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW900k23h23 : Mid.Policy := ⟨900, 912, 8, 5, 8265, 98550, false⟩

private theorem gainW900k23h23 : WorstPoint.Gram.checkGain false 23 50983 900 13 = true := by
  decide +kernel

private theorem tollW900k23h23 : WorstPoint.hitToll policyW900k23h23 23 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW900k23h23_0 : entry false policyW900k23h23 23 23 254000 147274 5 999 = true := by
  decide +kernel

private theorem partW900k23h23_1 : entry false policyW900k23h23 23 23 147274 128230 5 999 = true := by
  decide +kernel

private theorem partW900k23h23_2 : entry false policyW900k23h23 23 23 128230 125289 5 999 = true := by
  decide +kernel

private theorem partW900k23h23_3 : entry false policyW900k23h23 23 23 125289 124833 5 999 = true := by
  decide +kernel

private theorem partW900k23h23_4 : entry false policyW900k23h23 23 23 124833 117226 5 999 = true := by
  decide +kernel

private theorem partW900k23h23_5 : entry false policyW900k23h23 23 23 117226 111116 5 999 = true := by
  decide +kernel

private theorem partW900k23h23_6 : entry false policyW900k23h23 23 23 111116 107726 5 999 = true := by
  decide +kernel

private theorem partW900k23h23_7 : entry false policyW900k23h23 23 23 107726 92767 6 999 = true := by
  decide +kernel

private theorem partW900k23h23_8 : entry false policyW900k23h23 23 23 92767 81022 6 0 = true := by
  decide +kernel

private theorem partW900k23h23_9 : entry false policyW900k23h23 23 23 81022 66311 5 0 = true := by
  decide +kernel

private theorem partW900k23h23_10 : entry false policyW900k23h23 23 23 66311 47103 5 0 = true := by
  decide +kernel

private theorem partW900k23h23_11 : entry false policyW900k23h23 23 23 47103 20948 5 0 = true := by
  decide +kernel

private theorem partW900k23h23_12 : entry false policyW900k23h23 23 23 20948 0 3 0 = true := by
  decide +kernel

private theorem coverW900k23h23 : Covers false policyW900k23h23 23 23 :=
  ChainAt.cons partW900k23h23_0 (ChainAt.cons partW900k23h23_1 (ChainAt.cons partW900k23h23_2 (ChainAt.cons partW900k23h23_3 (ChainAt.cons partW900k23h23_4 (ChainAt.cons partW900k23h23_5 (ChainAt.cons partW900k23h23_6 (ChainAt.cons partW900k23h23_7 (ChainAt.cons partW900k23h23_8 (ChainAt.cons partW900k23h23_9 (ChainAt.cons partW900k23h23_10 (ChainAt.cons partW900k23h23_11 (ChainAt.endAt partW900k23h23_12))))))))))))

theorem rangeW900k23h23 : Section false 900 912 23 23 :=
  section_of (p:=8265) (u:=98550) (P:=50983) coverW900k23h23 tollW900k23h23 gainW900k23h23
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
