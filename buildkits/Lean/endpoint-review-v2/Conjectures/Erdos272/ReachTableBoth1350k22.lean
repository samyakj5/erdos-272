module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1350 through 1385 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1350k22 : Mid.Policy := ⟨1350, 1385, 0, 0, 13106, 95174, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1350k22 : WorstPoint.checkGains 22 56027 1350 36 = true := by decide +kernel

private theorem partBoth1350k22_22_0 : entry policyBoth1350k22 22 22 254000 141877 2 1 = true := by decide +kernel

private theorem partBoth1350k22_22_1 : entry policyBoth1350k22 22 22 141877 102032 3 1 = true := by decide +kernel

private theorem partBoth1350k22_22_2 : entry policyBoth1350k22 22 22 102032 70214 4 1 = true := by decide +kernel

private theorem partBoth1350k22_22_3 : entry policyBoth1350k22 22 22 70214 58008 4 1 = true := by decide +kernel

private theorem partBoth1350k22_22_4 : entry policyBoth1350k22 22 22 58008 47255 5 1 = true := by decide +kernel

private theorem partBoth1350k22_22_5 : entry policyBoth1350k22 22 22 47255 40695 5 1 = true := by decide +kernel

private theorem partBoth1350k22_22_6 : entry policyBoth1350k22 22 22 40695 36274 5 1 = true := by decide +kernel

private theorem partBoth1350k22_22_7 : entry policyBoth1350k22 22 22 36274 33380 5 1 = true := by decide +kernel

private theorem partBoth1350k22_22_8 : entry policyBoth1350k22 22 22 33380 31333 5 1 = true := by decide +kernel

private theorem partBoth1350k22_22_9 : entry policyBoth1350k22 22 22 31333 29831 5 1 = true := by decide +kernel

private theorem partBoth1350k22_22_10 : entry policyBoth1350k22 22 22 29831 28771 5 1 = true := by decide +kernel

private theorem partBoth1350k22_22_11 : entry policyBoth1350k22 22 22 28771 28050 5 1 = true := by decide +kernel

private theorem partBoth1350k22_22_12 : entry policyBoth1350k22 22 22 28050 27642 5 1 = true := by decide +kernel

private theorem partBoth1350k22_22_13 : entry policyBoth1350k22 22 22 27642 27257 5 0 = true := by decide +kernel

private theorem partBoth1350k22_22_14 : entry policyBoth1350k22 22 22 27257 26175 5 0 = true := by decide +kernel

private theorem partBoth1350k22_22_15 : entry policyBoth1350k22 22 22 26175 23387 5 0 = true := by decide +kernel

private theorem partBoth1350k22_22_16 : entry policyBoth1350k22 22 22 23387 18186 4 0 = true := by decide +kernel

private theorem partBoth1350k22_22_17 : entry policyBoth1350k22 22 22 18186 4495 4 0 = true := by decide +kernel

private theorem partBoth1350k22_22_18 : entry policyBoth1350k22 22 22 4495 0 2 0 = true := by decide +kernel

theorem cBoth1350k22_22 : Covers policyBoth1350k22 22 22 :=
  ChainAt.cons partBoth1350k22_22_0 (ChainAt.cons partBoth1350k22_22_1 (ChainAt.cons partBoth1350k22_22_2 (ChainAt.cons partBoth1350k22_22_3 (ChainAt.cons partBoth1350k22_22_4 (ChainAt.cons partBoth1350k22_22_5 (ChainAt.cons partBoth1350k22_22_6 (ChainAt.cons partBoth1350k22_22_7 (ChainAt.cons partBoth1350k22_22_8 (ChainAt.cons partBoth1350k22_22_9 (ChainAt.cons partBoth1350k22_22_10 (ChainAt.cons partBoth1350k22_22_11 (ChainAt.cons partBoth1350k22_22_12 (ChainAt.cons partBoth1350k22_22_13 (ChainAt.cons partBoth1350k22_22_14 (ChainAt.cons partBoth1350k22_22_15 (ChainAt.cons partBoth1350k22_22_16 (ChainAt.cons partBoth1350k22_22_17 (ChainAt.endAt partBoth1350k22_22_18))))))))))))))))))

theorem tableBoth1350k22 : Table policyBoth1350k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1350k22_22⟩

end Conjectures.Erdos272.ShortBound.Reach
