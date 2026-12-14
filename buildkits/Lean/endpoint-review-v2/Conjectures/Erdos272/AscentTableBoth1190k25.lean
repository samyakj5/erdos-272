module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1190 through 1199 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1190k25 : Mid.Policy := ⟨1190, 1199, 7, 5, 9144, 97462, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1190k25 : WorstPoint.checkGains 25 60175 1190 10 = true := by decide +kernel

private theorem partBoth1190k25_25_0 : entry policyBoth1190k25 25 25 254000 170990 4 2 = true := by decide +kernel

private theorem partBoth1190k25_25_1 : entry policyBoth1190k25 25 25 170990 162939 5 2 = true := by decide +kernel

private theorem partBoth1190k25_25_2 : entry policyBoth1190k25 25 25 162939 129037 5 4 = true := by decide +kernel

private theorem partBoth1190k25_25_3 : entry policyBoth1190k25 25 25 129037 124000 5 4 = true := by decide +kernel

private theorem partBoth1190k25_25_4 : entry policyBoth1190k25 25 25 124000 117451 5 4 = true := by decide +kernel

private theorem partBoth1190k25_25_5 : entry policyBoth1190k25 25 25 117451 113731 5 4 = true := by decide +kernel

private theorem partBoth1190k25_25_6 : entry policyBoth1190k25 25 25 113731 105037 5 6 = true := by decide +kernel

private theorem partBoth1190k25_25_7 : entry policyBoth1190k25 25 25 105037 95336 5 9 = true := by decide +kernel

private theorem partBoth1190k25_25_8 : entry policyBoth1190k25 25 25 95336 85396 6 14 = true := by decide +kernel

private theorem partBoth1190k25_25_9 : entry policyBoth1190k25 25 25 85396 78625 6 21 = true := by decide +kernel

private theorem partBoth1190k25_25_10 : entry policyBoth1190k25 25 25 78625 73273 6 32 = true := by decide +kernel

private theorem partBoth1190k25_25_11 : entry policyBoth1190k25 25 25 73273 70984 5 32 = true := by decide +kernel

private theorem partBoth1190k25_25_12 : entry policyBoth1190k25 25 25 70984 68038 5 32 = true := by decide +kernel

private theorem partBoth1190k25_25_13 : entry policyBoth1190k25 25 25 68038 63846 5 32 = true := by decide +kernel

private theorem partBoth1190k25_25_14 : entry policyBoth1190k25 25 25 63846 59950 5 21 = true := by decide +kernel

private theorem partBoth1190k25_25_15 : entry policyBoth1190k25 25 25 59950 54365 5 21 = true := by decide +kernel

private theorem partBoth1190k25_25_16 : entry policyBoth1190k25 25 25 54365 46184 5 21 = true := by decide +kernel

private theorem partBoth1190k25_25_17 : entry policyBoth1190k25 25 25 46184 35818 5 14 = true := by decide +kernel

private theorem partBoth1190k25_25_18 : entry policyBoth1190k25 25 25 35818 28674 4 6 = true := by decide +kernel

private theorem partBoth1190k25_25_19 : entry policyBoth1190k25 25 25 28674 16695 4 6 = true := by decide +kernel

private theorem partBoth1190k25_25_20 : entry policyBoth1190k25 25 25 16695 9980 3 4 = true := by decide +kernel

private theorem partBoth1190k25_25_21 : entry policyBoth1190k25 25 25 9980 0 2 4 = true := by decide +kernel

theorem cBoth1190k25_25 : Covers policyBoth1190k25 25 25 :=
  ChainAt.cons partBoth1190k25_25_0 (ChainAt.cons partBoth1190k25_25_1 (ChainAt.cons partBoth1190k25_25_2 (ChainAt.cons partBoth1190k25_25_3 (ChainAt.cons partBoth1190k25_25_4 (ChainAt.cons partBoth1190k25_25_5 (ChainAt.cons partBoth1190k25_25_6 (ChainAt.cons partBoth1190k25_25_7 (ChainAt.cons partBoth1190k25_25_8 (ChainAt.cons partBoth1190k25_25_9 (ChainAt.cons partBoth1190k25_25_10 (ChainAt.cons partBoth1190k25_25_11 (ChainAt.cons partBoth1190k25_25_12 (ChainAt.cons partBoth1190k25_25_13 (ChainAt.cons partBoth1190k25_25_14 (ChainAt.cons partBoth1190k25_25_15 (ChainAt.cons partBoth1190k25_25_16 (ChainAt.cons partBoth1190k25_25_17 (ChainAt.cons partBoth1190k25_25_18 (ChainAt.cons partBoth1190k25_25_19 (ChainAt.cons partBoth1190k25_25_20 (ChainAt.endAt partBoth1190k25_25_21)))))))))))))))))))))

theorem tableBoth1190k25 : Table policyBoth1190k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1190k25_25⟩

end Conjectures.Erdos272.ShortBound.Ascent
