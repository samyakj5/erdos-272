module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 32 to 44. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS690k32h44 : Mid.Policy := ⟨690, 739, 8, 5, 14790, 112563, false⟩

private theorem gainS690k32h44 : WorstPoint.Gram.checkGain true 32 83722 690 50 = true := by
  decide +kernel

private theorem tollS690k32h44 : WorstPoint.hitToll policyS690k32h44 45 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS690k32h44_0 : entry true policyS690k32h44 32 44 254000 76542 7 0 0 1000000 = true := by
  decide +kernel

private theorem partS690k32h44_1 : entry true policyS690k32h44 32 44 76542 0 4 0 0 1000000 = true := by
  decide +kernel

private theorem coverS690k32h44 : Covers true policyS690k32h44 32 44 :=
  ChainAt.cons partS690k32h44_0 (ChainAt.endAt partS690k32h44_1)

theorem rangeS690k32h44 : Section true 690 739 32 44 :=
  section_of (p:=14790) (u:=112563) (P:=83722) coverS690k32h44 tollS690k32h44 gainS690k32h44
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
