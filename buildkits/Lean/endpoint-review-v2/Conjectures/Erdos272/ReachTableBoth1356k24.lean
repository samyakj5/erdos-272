module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1356 through 1409 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1356k24 : Mid.Policy := ⟨1356, 1409, 0, 0, 13104, 95770, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1356k24 : WorstPoint.checkGains 24 60266 1356 54 = true := by decide +kernel

private theorem partBoth1356k24_24_0 : entry policyBoth1356k24 24 24 254000 170784 2 1 = true := by decide +kernel

private theorem partBoth1356k24_24_1 : entry policyBoth1356k24 24 24 170784 121465 3 1 = true := by decide +kernel

private theorem partBoth1356k24_24_2 : entry policyBoth1356k24 24 24 121465 90425 4 1 = true := by decide +kernel

private theorem partBoth1356k24_24_3 : entry policyBoth1356k24 24 24 90425 68588 5 1 = true := by decide +kernel

private theorem partBoth1356k24_24_4 : entry policyBoth1356k24 24 24 68588 59176 5 1 = true := by decide +kernel

private theorem partBoth1356k24_24_5 : entry policyBoth1356k24 24 24 59176 52829 6 1 = true := by decide +kernel

private theorem partBoth1356k24_24_6 : entry policyBoth1356k24 24 24 52829 49081 6 1 = true := by decide +kernel

private theorem partBoth1356k24_24_7 : entry policyBoth1356k24 24 24 49081 46598 6 1 = true := by decide +kernel

private theorem partBoth1356k24_24_8 : entry policyBoth1356k24 24 24 46598 45032 6 1 = true := by decide +kernel

private theorem partBoth1356k24_24_9 : entry policyBoth1356k24 24 24 45032 44002 6 1 = true := by decide +kernel

private theorem partBoth1356k24_24_10 : entry policyBoth1356k24 24 24 44002 43038 6 1 = true := by decide +kernel

private theorem partBoth1356k24_24_11 : entry policyBoth1356k24 24 24 43038 41714 5 0 = true := by decide +kernel

private theorem partBoth1356k24_24_12 : entry policyBoth1356k24 24 24 41714 39565 5 0 = true := by decide +kernel

private theorem partBoth1356k24_24_13 : entry policyBoth1356k24 24 24 39565 35666 5 0 = true := by decide +kernel

private theorem partBoth1356k24_24_14 : entry policyBoth1356k24 24 24 35666 28809 5 0 = true := by decide +kernel

private theorem partBoth1356k24_24_15 : entry policyBoth1356k24 24 24 28809 18292 4 0 = true := by decide +kernel

private theorem partBoth1356k24_24_16 : entry policyBoth1356k24 24 24 18292 1133 3 0 = true := by decide +kernel

private theorem partBoth1356k24_24_17 : entry policyBoth1356k24 24 24 1133 0 1 1 = true := by decide +kernel

theorem cBoth1356k24_24 : Covers policyBoth1356k24 24 24 :=
  ChainAt.cons partBoth1356k24_24_0 (ChainAt.cons partBoth1356k24_24_1 (ChainAt.cons partBoth1356k24_24_2 (ChainAt.cons partBoth1356k24_24_3 (ChainAt.cons partBoth1356k24_24_4 (ChainAt.cons partBoth1356k24_24_5 (ChainAt.cons partBoth1356k24_24_6 (ChainAt.cons partBoth1356k24_24_7 (ChainAt.cons partBoth1356k24_24_8 (ChainAt.cons partBoth1356k24_24_9 (ChainAt.cons partBoth1356k24_24_10 (ChainAt.cons partBoth1356k24_24_11 (ChainAt.cons partBoth1356k24_24_12 (ChainAt.cons partBoth1356k24_24_13 (ChainAt.cons partBoth1356k24_24_14 (ChainAt.cons partBoth1356k24_24_15 (ChainAt.cons partBoth1356k24_24_16 (ChainAt.endAt partBoth1356k24_24_17)))))))))))))))))

theorem tableBoth1356k24 : Table policyBoth1356k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1356k24_24⟩

end Conjectures.Erdos272.ShortBound.Reach
