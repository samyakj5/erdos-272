module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW690k11h11 : Mid.Policy := ⟨690, 739, 8, 5, 6818, 91678, false⟩

private theorem gainW690k11h11 : WorstPoint.Gram.checkGain false 11 21987 690 50 = true := by
  decide +kernel

private theorem tollW690k11h11 : WorstPoint.hitToll policyW690k11h11 11 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW690k11h11_0 : entry false policyW690k11h11 11 11 254000 77888 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW690k11h11_1 : entry false policyW690k11h11 11 11 77888 48782 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k11h11_2 : entry false policyW690k11h11 11 11 48782 33109 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k11h11_3 : entry false policyW690k11h11 11 11 33109 24955 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k11h11_4 : entry false policyW690k11h11 11 11 24955 19508 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k11h11_5 : entry false policyW690k11h11 11 11 19508 11581 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k11h11_6 : entry false policyW690k11h11 11 11 11581 0 3 999 0 1000000 = true := by
  decide +kernel

private theorem coverW690k11h11 : Covers false policyW690k11h11 11 11 :=
  ChainAt.cons partW690k11h11_0 (ChainAt.cons partW690k11h11_1 (ChainAt.cons partW690k11h11_2 (ChainAt.cons partW690k11h11_3 (ChainAt.cons partW690k11h11_4 (ChainAt.cons partW690k11h11_5 (ChainAt.endAt partW690k11h11_6))))))

theorem rangeW690k11h11 : Section false 690 739 11 11 :=
  section_of (p:=6818) (u:=91678) (P:=21987) coverW690k11h11 tollW690k11h11 gainW690k11h11
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
