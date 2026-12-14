module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 10 to 10. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW690k10h10 : Mid.Policy := ⟨690, 739, 8, 5, 6185, 90733, false⟩

private theorem gainW690k10h10 : WorstPoint.Gram.checkGain false 10 19193 690 50 = true := by
  decide +kernel

private theorem tollW690k10h10 : WorstPoint.hitToll policyW690k10h10 10 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW690k10h10_0 : entry false policyW690k10h10 10 10 254000 49847 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW690k10h10_1 : entry false policyW690k10h10 10 10 49847 26067 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k10h10_2 : entry false policyW690k10h10 10 10 26067 11259 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k10h10_3 : entry false policyW690k10h10 10 10 11259 0 2 999 0 1000000 = true := by
  decide +kernel

private theorem coverW690k10h10 : Covers false policyW690k10h10 10 10 :=
  ChainAt.cons partW690k10h10_0 (ChainAt.cons partW690k10h10_1 (ChainAt.cons partW690k10h10_2 (ChainAt.endAt partW690k10h10_3)))

theorem rangeW690k10h10 : Section false 690 739 10 10 :=
  section_of (p:=6185) (u:=90733) (P:=19193) coverW690k10h10 tollW690k10h10 gainW690k10h10
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
