module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1320 through 1329 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1320k22 : Mid.Policy := ⟨1320, 1329, 0, 0, 13272, 95448, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1320k22 : WorstPoint.checkGains 22 55429 1320 10 = true := by decide +kernel

private theorem partBoth1320k22_22_0 : entry policyBoth1320k22 22 22 254000 144806 2 1 = true := by decide +kernel

private theorem partBoth1320k22_22_1 : entry policyBoth1320k22 22 22 144806 103606 3 1 = true := by decide +kernel

private theorem partBoth1320k22_22_2 : entry policyBoth1320k22 22 22 103606 71778 4 1 = true := by decide +kernel

private theorem partBoth1320k22_22_3 : entry policyBoth1320k22 22 22 71778 59498 4 1 = true := by decide +kernel

private theorem partBoth1320k22_22_4 : entry policyBoth1320k22 22 22 59498 48471 5 1 = true := by decide +kernel

private theorem partBoth1320k22_22_5 : entry policyBoth1320k22 22 22 48471 42114 5 1 = true := by decide +kernel

private theorem partBoth1320k22_22_6 : entry policyBoth1320k22 22 22 42114 38045 5 1 = true := by decide +kernel

private theorem partBoth1320k22_22_7 : entry policyBoth1320k22 22 22 38045 35493 5 1 = true := by decide +kernel

private theorem partBoth1320k22_22_8 : entry policyBoth1320k22 22 22 35493 33581 5 1 = true := by decide +kernel

private theorem partBoth1320k22_22_9 : entry policyBoth1320k22 22 22 33581 32538 5 1 = true := by decide +kernel

private theorem partBoth1320k22_22_10 : entry policyBoth1320k22 22 22 32538 31630 5 1 = true := by decide +kernel

private theorem partBoth1320k22_22_11 : entry policyBoth1320k22 22 22 31630 30927 5 1 = true := by decide +kernel

private theorem partBoth1320k22_22_12 : entry policyBoth1320k22 22 22 30927 30449 5 1 = true := by decide +kernel

private theorem partBoth1320k22_22_13 : entry policyBoth1320k22 22 22 30449 30161 5 1 = true := by decide +kernel

private theorem partBoth1320k22_22_14 : entry policyBoth1320k22 22 22 30161 29983 5 1 = true := by decide +kernel

private theorem partBoth1320k22_22_15 : entry policyBoth1320k22 22 22 29983 29656 5 0 = true := by decide +kernel

private theorem partBoth1320k22_22_16 : entry policyBoth1320k22 22 22 29656 29020 5 0 = true := by decide +kernel

private theorem partBoth1320k22_22_17 : entry policyBoth1320k22 22 22 29020 27781 5 0 = true := by decide +kernel

private theorem partBoth1320k22_22_18 : entry policyBoth1320k22 22 22 27781 24886 5 0 = true := by decide +kernel

private theorem partBoth1320k22_22_19 : entry policyBoth1320k22 22 22 24886 19465 4 0 = true := by decide +kernel

private theorem partBoth1320k22_22_20 : entry policyBoth1320k22 22 22 19465 6147 4 0 = true := by decide +kernel

private theorem partBoth1320k22_22_21 : entry policyBoth1320k22 22 22 6147 0 2 0 = true := by decide +kernel

theorem cBoth1320k22_22 : Covers policyBoth1320k22 22 22 :=
  ChainAt.cons partBoth1320k22_22_0 (ChainAt.cons partBoth1320k22_22_1 (ChainAt.cons partBoth1320k22_22_2 (ChainAt.cons partBoth1320k22_22_3 (ChainAt.cons partBoth1320k22_22_4 (ChainAt.cons partBoth1320k22_22_5 (ChainAt.cons partBoth1320k22_22_6 (ChainAt.cons partBoth1320k22_22_7 (ChainAt.cons partBoth1320k22_22_8 (ChainAt.cons partBoth1320k22_22_9 (ChainAt.cons partBoth1320k22_22_10 (ChainAt.cons partBoth1320k22_22_11 (ChainAt.cons partBoth1320k22_22_12 (ChainAt.cons partBoth1320k22_22_13 (ChainAt.cons partBoth1320k22_22_14 (ChainAt.cons partBoth1320k22_22_15 (ChainAt.cons partBoth1320k22_22_16 (ChainAt.cons partBoth1320k22_22_17 (ChainAt.cons partBoth1320k22_22_18 (ChainAt.cons partBoth1320k22_22_19 (ChainAt.cons partBoth1320k22_22_20 (ChainAt.endAt partBoth1320k22_22_21)))))))))))))))))))))

theorem tableBoth1320k22 : Table policyBoth1320k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1320k22_22⟩

end Conjectures.Erdos272.ShortBound.Reach
