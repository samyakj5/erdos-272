module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1330 through 1349 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1330k22 : Mid.Policy := ⟨1330, 1349, 0, 0, 13219, 95355, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1330k22 : WorstPoint.checkGains 22 55682 1330 20 = true := by decide +kernel

private theorem partBoth1330k22_22_0 : entry policyBoth1330k22 22 22 254000 143813 2 1 = true := by decide +kernel

private theorem partBoth1330k22_22_1 : entry policyBoth1330k22 22 22 143813 103430 3 1 = true := by decide +kernel

private theorem partBoth1330k22_22_2 : entry policyBoth1330k22 22 22 103430 71584 4 1 = true := by decide +kernel

private theorem partBoth1330k22_22_3 : entry policyBoth1330k22 22 22 71584 59282 4 1 = true := by decide +kernel

private theorem partBoth1330k22_22_4 : entry policyBoth1330k22 22 22 59282 48531 5 1 = true := by decide +kernel

private theorem partBoth1330k22_22_5 : entry policyBoth1330k22 22 22 48531 42113 5 1 = true := by decide +kernel

private theorem partBoth1330k22_22_6 : entry policyBoth1330k22 22 22 42113 37848 5 1 = true := by decide +kernel

private theorem partBoth1330k22_22_7 : entry policyBoth1330k22 22 22 37848 35163 5 1 = true := by decide +kernel

private theorem partBoth1330k22_22_8 : entry policyBoth1330k22 22 22 35163 33168 5 1 = true := by decide +kernel

private theorem partBoth1330k22_22_9 : entry policyBoth1330k22 22 22 33168 32044 5 1 = true := by decide +kernel

private theorem partBoth1330k22_22_10 : entry policyBoth1330k22 22 22 32044 31078 5 1 = true := by decide +kernel

private theorem partBoth1330k22_22_11 : entry policyBoth1330k22 22 22 31078 30323 5 1 = true := by decide +kernel

private theorem partBoth1330k22_22_12 : entry policyBoth1330k22 22 22 30323 29786 5 1 = true := by decide +kernel

private theorem partBoth1330k22_22_13 : entry policyBoth1330k22 22 22 29786 29474 5 1 = true := by decide +kernel

private theorem partBoth1330k22_22_14 : entry policyBoth1330k22 22 22 29474 29284 5 1 = true := by decide +kernel

private theorem partBoth1330k22_22_15 : entry policyBoth1330k22 22 22 29284 29163 5 0 = true := by decide +kernel

private theorem partBoth1330k22_22_16 : entry policyBoth1330k22 22 22 29163 28932 5 0 = true := by decide +kernel

private theorem partBoth1330k22_22_17 : entry policyBoth1330k22 22 22 28932 28483 5 0 = true := by decide +kernel

private theorem partBoth1330k22_22_18 : entry policyBoth1330k22 22 22 28483 27569 5 0 = true := by decide +kernel

private theorem partBoth1330k22_22_19 : entry policyBoth1330k22 22 22 27569 25311 5 0 = true := by decide +kernel

private theorem partBoth1330k22_22_20 : entry policyBoth1330k22 22 22 25311 21722 4 0 = true := by decide +kernel

private theorem partBoth1330k22_22_21 : entry policyBoth1330k22 22 22 21722 12266 4 0 = true := by decide +kernel

private theorem partBoth1330k22_22_22 : entry policyBoth1330k22 22 22 12266 0 3 0 = true := by decide +kernel

theorem cBoth1330k22_22 : Covers policyBoth1330k22 22 22 :=
  ChainAt.cons partBoth1330k22_22_0 (ChainAt.cons partBoth1330k22_22_1 (ChainAt.cons partBoth1330k22_22_2 (ChainAt.cons partBoth1330k22_22_3 (ChainAt.cons partBoth1330k22_22_4 (ChainAt.cons partBoth1330k22_22_5 (ChainAt.cons partBoth1330k22_22_6 (ChainAt.cons partBoth1330k22_22_7 (ChainAt.cons partBoth1330k22_22_8 (ChainAt.cons partBoth1330k22_22_9 (ChainAt.cons partBoth1330k22_22_10 (ChainAt.cons partBoth1330k22_22_11 (ChainAt.cons partBoth1330k22_22_12 (ChainAt.cons partBoth1330k22_22_13 (ChainAt.cons partBoth1330k22_22_14 (ChainAt.cons partBoth1330k22_22_15 (ChainAt.cons partBoth1330k22_22_16 (ChainAt.cons partBoth1330k22_22_17 (ChainAt.cons partBoth1330k22_22_18 (ChainAt.cons partBoth1330k22_22_19 (ChainAt.cons partBoth1330k22_22_20 (ChainAt.cons partBoth1330k22_22_21 (ChainAt.endAt partBoth1330k22_22_22))))))))))))))))))))))

theorem tableBoth1330k22 : Table policyBoth1330k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1330k22_22⟩

end Conjectures.Erdos272.ShortBound.Reach
