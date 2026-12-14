module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 950 to 999, witness sizes 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW950k22h22 : Mid.Policy := ⟨950, 999, 8, 5, 7697, 97261, false⟩

private theorem gainW950k22h22 : WorstPoint.Gram.checkGain false 22 50201 950 50 = true := by
  decide +kernel

private theorem tollW950k22h22 : WorstPoint.hitToll policyW950k22h22 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW950k22h22_0 : entry false policyW950k22h22 22 22 254000 139097 5 999 = true := by
  decide +kernel

private theorem partW950k22h22_1 : entry false policyW950k22h22 22 22 139097 120958 5 999 = true := by
  decide +kernel

private theorem partW950k22h22_2 : entry false policyW950k22h22 22 22 120958 108306 5 999 = true := by
  decide +kernel

private theorem partW950k22h22_3 : entry false policyW950k22h22 22 22 108306 85495 5 999 = true := by
  decide +kernel

private theorem partW950k22h22_4 : entry false policyW950k22h22 22 22 85495 74235 6 999 = true := by
  decide +kernel

private theorem partW950k22h22_5 : entry false policyW950k22h22 22 22 74235 67861 6 999 = true := by
  decide +kernel

private theorem partW950k22h22_6 : entry false policyW950k22h22 22 22 67861 64255 6 999 = true := by
  decide +kernel

private theorem partW950k22h22_7 : entry false policyW950k22h22 22 22 64255 59214 5 0 = true := by
  decide +kernel

private theorem partW950k22h22_8 : entry false policyW950k22h22 22 22 59214 51713 5 0 = true := by
  decide +kernel

private theorem partW950k22h22_9 : entry false policyW950k22h22 22 22 51713 40343 5 0 = true := by
  decide +kernel

private theorem partW950k22h22_10 : entry false policyW950k22h22 22 22 40343 22431 5 0 = true := by
  decide +kernel

private theorem partW950k22h22_11 : entry false policyW950k22h22 22 22 22431 0 3 0 = true := by
  decide +kernel

private theorem coverW950k22h22 : Covers false policyW950k22h22 22 22 :=
  ChainAt.cons partW950k22h22_0 (ChainAt.cons partW950k22h22_1 (ChainAt.cons partW950k22h22_2 (ChainAt.cons partW950k22h22_3 (ChainAt.cons partW950k22h22_4 (ChainAt.cons partW950k22h22_5 (ChainAt.cons partW950k22h22_6 (ChainAt.cons partW950k22h22_7 (ChainAt.cons partW950k22h22_8 (ChainAt.cons partW950k22h22_9 (ChainAt.cons partW950k22h22_10 (ChainAt.endAt partW950k22h22_11)))))))))))

theorem rangeW950k22h22 : Section false 950 999 22 22 :=
  section_of (p:=7697) (u:=97261) (P:=50201) coverW950k22h22 tollW950k22h22 gainW950k22h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
