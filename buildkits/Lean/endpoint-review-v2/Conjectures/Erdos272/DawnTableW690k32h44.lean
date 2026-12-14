module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 32 to 44. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW690k32h44 : Mid.Policy := ⟨690, 739, 8, 5, 14596, 102009, false⟩

private theorem gainW690k32h44 : WorstPoint.Gram.checkGain false 32 52523 690 50 = true := by
  decide +kernel

private theorem tollW690k32h44 : WorstPoint.hitToll policyW690k32h44 44 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW690k32h44_0 : entry false policyW690k32h44 32 44 254000 93298 7 0 0 1000000 = true := by
  decide +kernel

private theorem partW690k32h44_1 : entry false policyW690k32h44 32 44 93298 21547 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW690k32h44_2 : entry false policyW690k32h44 32 44 21547 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem coverW690k32h44 : Covers false policyW690k32h44 32 44 :=
  ChainAt.cons partW690k32h44_0 (ChainAt.cons partW690k32h44_1 (ChainAt.endAt partW690k32h44_2))

theorem rangeW690k32h44 : Section false 690 739 32 44 :=
  section_of (p:=14596) (u:=102009) (P:=52523) coverW690k32h44 tollW690k32h44 gainW690k32h44
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
