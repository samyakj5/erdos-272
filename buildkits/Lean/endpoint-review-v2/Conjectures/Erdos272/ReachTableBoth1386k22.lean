module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1386 through 1458 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1386k22 : Mid.Policy := ⟨1386, 1458, 0, 0, 12925, 94805, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1386k22 : WorstPoint.checkGains 22 56554 1386 73 = true := by decide +kernel

private theorem partBoth1386k22_22_0 : entry policyBoth1386k22 22 22 254000 138278 2 1 = true := by decide +kernel

private theorem partBoth1386k22_22_1 : entry policyBoth1386k22 22 22 138278 100173 3 1 = true := by decide +kernel

private theorem partBoth1386k22_22_2 : entry policyBoth1386k22 22 22 100173 68871 4 1 = true := by decide +kernel

private theorem partBoth1386k22_22_3 : entry policyBoth1386k22 22 22 68871 56253 4 1 = true := by decide +kernel

private theorem partBoth1386k22_22_4 : entry policyBoth1386k22 22 22 56253 45603 5 1 = true := by decide +kernel

private theorem partBoth1386k22_22_5 : entry policyBoth1386k22 22 22 45603 39017 5 1 = true := by decide +kernel

private theorem partBoth1386k22_22_6 : entry policyBoth1386k22 22 22 39017 34587 5 1 = true := by decide +kernel

private theorem partBoth1386k22_22_7 : entry policyBoth1386k22 22 22 34587 31606 5 1 = true := by decide +kernel

private theorem partBoth1386k22_22_8 : entry policyBoth1386k22 22 22 31606 29428 5 1 = true := by decide +kernel

private theorem partBoth1386k22_22_9 : entry policyBoth1386k22 22 22 29428 27805 5 1 = true := by decide +kernel

private theorem partBoth1386k22_22_10 : entry policyBoth1386k22 22 22 27805 26301 5 1 = true := by decide +kernel

private theorem partBoth1386k22_22_11 : entry policyBoth1386k22 22 22 26301 25380 5 1 = true := by decide +kernel

private theorem partBoth1386k22_22_12 : entry policyBoth1386k22 22 22 25380 24120 5 1 = true := by decide +kernel

private theorem partBoth1386k22_22_13 : entry policyBoth1386k22 22 22 24120 21738 5 0 = true := by decide +kernel

private theorem partBoth1386k22_22_14 : entry policyBoth1386k22 22 22 21738 16640 4 0 = true := by decide +kernel

private theorem partBoth1386k22_22_15 : entry policyBoth1386k22 22 22 16640 2496 4 0 = true := by decide +kernel

private theorem partBoth1386k22_22_16 : entry policyBoth1386k22 22 22 2496 0 1 1 = true := by decide +kernel

theorem cBoth1386k22_22 : Covers policyBoth1386k22 22 22 :=
  ChainAt.cons partBoth1386k22_22_0 (ChainAt.cons partBoth1386k22_22_1 (ChainAt.cons partBoth1386k22_22_2 (ChainAt.cons partBoth1386k22_22_3 (ChainAt.cons partBoth1386k22_22_4 (ChainAt.cons partBoth1386k22_22_5 (ChainAt.cons partBoth1386k22_22_6 (ChainAt.cons partBoth1386k22_22_7 (ChainAt.cons partBoth1386k22_22_8 (ChainAt.cons partBoth1386k22_22_9 (ChainAt.cons partBoth1386k22_22_10 (ChainAt.cons partBoth1386k22_22_11 (ChainAt.cons partBoth1386k22_22_12 (ChainAt.cons partBoth1386k22_22_13 (ChainAt.cons partBoth1386k22_22_14 (ChainAt.cons partBoth1386k22_22_15 (ChainAt.endAt partBoth1386k22_22_16))))))))))))))))

theorem tableBoth1386k22 : Table policyBoth1386k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1386k22_22⟩

end Conjectures.Erdos272.ShortBound.Reach
