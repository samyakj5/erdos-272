module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1459 through 1499 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1459k22 : Mid.Policy := ⟨1459, 1499, 0, 0, 12361, 94746, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1459k22 : WorstPoint.checkGains 22 57644 1459 41 = true := by decide +kernel

private theorem partBoth1459k22_22_0 : entry policyBoth1459k22 22 22 254000 237674 1 1 = true := by decide +kernel

private theorem partBoth1459k22_22_1 : entry policyBoth1459k22 22 22 237674 127662 2 1 = true := by decide +kernel

private theorem partBoth1459k22_22_2 : entry policyBoth1459k22 22 22 127662 90451 3 1 = true := by decide +kernel

private theorem partBoth1459k22_22_3 : entry policyBoth1459k22 22 22 90451 58157 4 1 = true := by decide +kernel

private theorem partBoth1459k22_22_4 : entry policyBoth1459k22 22 22 58157 44707 4 1 = true := by decide +kernel

private theorem partBoth1459k22_22_5 : entry policyBoth1459k22 22 22 44707 32596 5 1 = true := by decide +kernel

private theorem partBoth1459k22_22_6 : entry policyBoth1459k22 22 22 32596 24541 5 1 = true := by decide +kernel

private theorem partBoth1459k22_22_7 : entry policyBoth1459k22 22 22 24541 18120 5 1 = true := by decide +kernel

private theorem partBoth1459k22_22_8 : entry policyBoth1459k22 22 22 18120 6551 4 0 = true := by decide +kernel

private theorem partBoth1459k22_22_9 : entry policyBoth1459k22 22 22 6551 0 2 0 = true := by decide +kernel

theorem cBoth1459k22_22 : Covers policyBoth1459k22 22 22 :=
  ChainAt.cons partBoth1459k22_22_0 (ChainAt.cons partBoth1459k22_22_1 (ChainAt.cons partBoth1459k22_22_2 (ChainAt.cons partBoth1459k22_22_3 (ChainAt.cons partBoth1459k22_22_4 (ChainAt.cons partBoth1459k22_22_5 (ChainAt.cons partBoth1459k22_22_6 (ChainAt.cons partBoth1459k22_22_7 (ChainAt.cons partBoth1459k22_22_8 (ChainAt.endAt partBoth1459k22_22_9)))))))))

theorem tableBoth1459k22 : Table policyBoth1459k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1459k22_22⟩

end Conjectures.Erdos272.ShortBound.Reach
