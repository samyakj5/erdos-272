module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 925 to 949, witness sizes 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW925k23h23 : Mid.Policy := ⟨925, 949, 8, 5, 8088, 98252, false⟩

private theorem gainW925k23h23 : WorstPoint.Gram.checkGain false 23 51711 925 25 = true := by
  decide +kernel

private theorem tollW925k23h23 : WorstPoint.hitToll policyW925k23h23 23 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW925k23h23_0 : entry false policyW925k23h23 23 23 254000 144108 5 999 = true := by
  decide +kernel

private theorem partW925k23h23_1 : entry false policyW925k23h23 23 23 144108 124870 5 999 = true := by
  decide +kernel

private theorem partW925k23h23_2 : entry false policyW925k23h23 23 23 124870 114450 5 999 = true := by
  decide +kernel

private theorem partW925k23h23_3 : entry false policyW925k23h23 23 23 114450 106652 5 999 = true := by
  decide +kernel

private theorem partW925k23h23_4 : entry false policyW925k23h23 23 23 106652 89366 6 999 = true := by
  decide +kernel

private theorem partW925k23h23_5 : entry false policyW925k23h23 23 23 89366 79225 6 0 = true := by
  decide +kernel

private theorem partW925k23h23_6 : entry false policyW925k23h23 23 23 79225 66292 5 0 = true := by
  decide +kernel

private theorem partW925k23h23_7 : entry false policyW925k23h23 23 23 66292 49133 5 0 = true := by
  decide +kernel

private theorem partW925k23h23_8 : entry false policyW925k23h23 23 23 49133 25568 5 0 = true := by
  decide +kernel

private theorem partW925k23h23_9 : entry false policyW925k23h23 23 23 25568 0 3 0 = true := by
  decide +kernel

private theorem coverW925k23h23 : Covers false policyW925k23h23 23 23 :=
  ChainAt.cons partW925k23h23_0 (ChainAt.cons partW925k23h23_1 (ChainAt.cons partW925k23h23_2 (ChainAt.cons partW925k23h23_3 (ChainAt.cons partW925k23h23_4 (ChainAt.cons partW925k23h23_5 (ChainAt.cons partW925k23h23_6 (ChainAt.cons partW925k23h23_7 (ChainAt.cons partW925k23h23_8 (ChainAt.endAt partW925k23h23_9)))))))))

theorem rangeW925k23h23 : Section false 925 949 23 23 :=
  section_of (p:=8088) (u:=98252) (P:=51711) coverW925k23h23 tollW925k23h23 gainW925k23h23
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
