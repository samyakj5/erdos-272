module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 8 to 9. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW690k8h9 : Mid.Policy := ⟨690, 739, 8, 5, 5969, 88741, false⟩

private theorem gainW690k8h9 : WorstPoint.Gram.checkGain false 8 13303 690 50 = true := by
  decide +kernel

private theorem tollW690k8h9 : WorstPoint.hitToll policyW690k8h9 9 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW690k8h9_0 : entry false policyW690k8h9 8 9 254000 24303 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW690k8h9_1 : entry false policyW690k8h9 8 9 24303 15642 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k8h9_2 : entry false policyW690k8h9 8 9 15642 4786 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k8h9_3 : entry false policyW690k8h9 8 9 4786 0 2 999 0 1000000 = true := by
  decide +kernel

private theorem coverW690k8h9 : Covers false policyW690k8h9 8 9 :=
  ChainAt.cons partW690k8h9_0 (ChainAt.cons partW690k8h9_1 (ChainAt.cons partW690k8h9_2 (ChainAt.endAt partW690k8h9_3)))

theorem rangeW690k8h9 : Section false 690 739 8 9 :=
  section_of (p:=5969) (u:=88741) (P:=13303) coverW690k8h9 tollW690k8h9 gainW690k8h9
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
