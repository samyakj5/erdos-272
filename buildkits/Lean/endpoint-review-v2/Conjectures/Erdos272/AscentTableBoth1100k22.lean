module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1109 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1100k22 : Mid.Policy := ⟨1100, 1109, 7, 5, 9328, 96789, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1100k22 : WorstPoint.checkGains 22 53064 1100 10 = true := by decide +kernel

private theorem partBoth1100k22_22_0 : entry policyBoth1100k22 22 22 254000 174583 2 1 = true := by decide +kernel

private theorem partBoth1100k22_22_1 : entry policyBoth1100k22 22 22 174583 123878 3 1 = true := by decide +kernel

private theorem partBoth1100k22_22_2 : entry policyBoth1100k22 22 22 123878 94988 4 1 = true := by decide +kernel

private theorem partBoth1100k22_22_3 : entry policyBoth1100k22 22 22 94988 78646 4 1 = true := by decide +kernel

private theorem partBoth1100k22_22_4 : entry policyBoth1100k22 22 22 78646 66153 5 1 = true := by decide +kernel

private theorem partBoth1100k22_22_5 : entry policyBoth1100k22 22 22 66153 59630 5 1 = true := by decide +kernel

private theorem partBoth1100k22_22_6 : entry policyBoth1100k22 22 22 59630 55873 5 1 = true := by decide +kernel

private theorem partBoth1100k22_22_7 : entry policyBoth1100k22 22 22 55873 53694 5 1 = true := by decide +kernel

private theorem partBoth1100k22_22_8 : entry policyBoth1100k22 22 22 53694 52453 5 1 = true := by decide +kernel

private theorem partBoth1100k22_22_9 : entry policyBoth1100k22 22 22 52453 51790 5 1 = true := by decide +kernel

private theorem partBoth1100k22_22_10 : entry policyBoth1100k22 22 22 51790 51447 5 1 = true := by decide +kernel

private theorem partBoth1100k22_22_11 : entry policyBoth1100k22 22 22 51447 50869 5 0 = true := by decide +kernel

private theorem partBoth1100k22_22_12 : entry policyBoth1100k22 22 22 50869 49878 5 0 = true := by decide +kernel

private theorem partBoth1100k22_22_13 : entry policyBoth1100k22 22 22 49878 48165 5 0 = true := by decide +kernel

private theorem partBoth1100k22_22_14 : entry policyBoth1100k22 22 22 48165 45384 5 0 = true := by decide +kernel

private theorem partBoth1100k22_22_15 : entry policyBoth1100k22 22 22 45384 40625 5 0 = true := by decide +kernel

private theorem partBoth1100k22_22_16 : entry policyBoth1100k22 22 22 40625 32300 5 0 = true := by decide +kernel

private theorem partBoth1100k22_22_17 : entry policyBoth1100k22 22 22 32300 18801 4 0 = true := by decide +kernel

private theorem partBoth1100k22_22_18 : entry policyBoth1100k22 22 22 18801 0 3 0 = true := by decide +kernel

theorem cBoth1100k22_22 : Covers policyBoth1100k22 22 22 :=
  ChainAt.cons partBoth1100k22_22_0 (ChainAt.cons partBoth1100k22_22_1 (ChainAt.cons partBoth1100k22_22_2 (ChainAt.cons partBoth1100k22_22_3 (ChainAt.cons partBoth1100k22_22_4 (ChainAt.cons partBoth1100k22_22_5 (ChainAt.cons partBoth1100k22_22_6 (ChainAt.cons partBoth1100k22_22_7 (ChainAt.cons partBoth1100k22_22_8 (ChainAt.cons partBoth1100k22_22_9 (ChainAt.cons partBoth1100k22_22_10 (ChainAt.cons partBoth1100k22_22_11 (ChainAt.cons partBoth1100k22_22_12 (ChainAt.cons partBoth1100k22_22_13 (ChainAt.cons partBoth1100k22_22_14 (ChainAt.cons partBoth1100k22_22_15 (ChainAt.cons partBoth1100k22_22_16 (ChainAt.cons partBoth1100k22_22_17 (ChainAt.endAt partBoth1100k22_22_18))))))))))))))))))

theorem tableBoth1100k22 : Table policyBoth1100k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1100k22_22⟩

end Conjectures.Erdos272.ShortBound.Ascent
