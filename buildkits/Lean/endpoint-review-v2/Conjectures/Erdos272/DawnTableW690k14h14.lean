module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW690k14h14 : Mid.Policy := ⟨690, 739, 8, 5, 7991, 94311, false⟩

private theorem gainW690k14h14 : WorstPoint.Gram.checkGain false 14 29770 690 50 = true := by
  decide +kernel

private theorem tollW690k14h14 : WorstPoint.hitToll policyW690k14h14 14 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW690k14h14_0 : entry false policyW690k14h14 14 14 254000 129510 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k14h14_1 : entry false policyW690k14h14 14 14 129510 102911 2 1442701 0 1000000 = true := by
  decide +kernel

private theorem partW690k14h14_2 : entry false policyW690k14h14 14 14 102911 79143 3 1286391 0 1000000 = true := by
  decide +kernel

private theorem partW690k14h14_3 : entry false policyW690k14h14 14 14 79143 62332 3 1128497 0 1000000 = true := by
  decide +kernel

private theorem partW690k14h14_4 : entry false policyW690k14h14 14 14 62332 50211 3 1001857 0 1000000 = true := by
  decide +kernel

private theorem partW690k14h14_5 : entry false policyW690k14h14 14 14 50211 41741 3 899515 0 1000000 = true := by
  decide +kernel

private theorem partW690k14h14_6 : entry false policyW690k14h14 14 14 41741 35560 4 820427 0 1000000 = true := by
  decide +kernel

private theorem partW690k14h14_7 : entry false policyW690k14h14 14 14 35560 29003 4 757497 0 1000000 = true := by
  decide +kernel

private theorem partW690k14h14_8 : entry false policyW690k14h14 14 14 29003 21828 4 684413 0 1000000 = true := by
  decide +kernel

private theorem partW690k14h14_9 : entry false policyW690k14h14 14 14 21828 13757 4 594175 0 1000000 = true := by
  decide +kernel

private theorem partW690k14h14_10 : entry false policyW690k14h14 14 14 13757 4612 4 472363 0 1000000 = true := by
  decide +kernel

private theorem partW690k14h14_11 : entry false policyW690k14h14 14 14 4612 0 2 274848 0 1000000 = true := by
  decide +kernel

private theorem coverW690k14h14 : Covers false policyW690k14h14 14 14 :=
  ChainAt.cons partW690k14h14_0 (ChainAt.cons partW690k14h14_1 (ChainAt.cons partW690k14h14_2 (ChainAt.cons partW690k14h14_3 (ChainAt.cons partW690k14h14_4 (ChainAt.cons partW690k14h14_5 (ChainAt.cons partW690k14h14_6 (ChainAt.cons partW690k14h14_7 (ChainAt.cons partW690k14h14_8 (ChainAt.cons partW690k14h14_9 (ChainAt.cons partW690k14h14_10 (ChainAt.endAt partW690k14h14_11)))))))))))

theorem rangeW690k14h14 : Section false 690 739 14 14 :=
  section_of (p:=7991) (u:=94311) (P:=29770) coverW690k14h14 tollW690k14h14 gainW690k14h14
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
