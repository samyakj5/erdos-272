module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1423 through 1499 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1423k23 : Mid.Policy := ⟨1423, 1499, 0, 0, 12674, 95000, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1423k23 : WorstPoint.checkGains 23 59166 1423 77 = true := by decide +kernel

private theorem partBoth1423k23_23_0 : entry policyBoth1423k23 23 23 254000 147003 2 1 = true := by decide +kernel

private theorem partBoth1423k23_23_1 : entry policyBoth1423k23 23 23 147003 104816 3 1 = true := by decide +kernel

private theorem partBoth1423k23_23_2 : entry policyBoth1423k23 23 23 104816 72197 4 1 = true := by decide +kernel

private theorem partBoth1423k23_23_3 : entry policyBoth1423k23 23 23 72197 54153 5 1 = true := by decide +kernel

private theorem partBoth1423k23_23_4 : entry policyBoth1423k23 23 23 54153 44657 5 1 = true := by decide +kernel

private theorem partBoth1423k23_23_5 : entry policyBoth1423k23 23 23 44657 38855 5 1 = true := by decide +kernel

private theorem partBoth1423k23_23_6 : entry policyBoth1423k23 23 23 38855 35187 5 1 = true := by decide +kernel

private theorem partBoth1423k23_23_7 : entry policyBoth1423k23 23 23 35187 31952 6 1 = true := by decide +kernel

private theorem partBoth1423k23_23_8 : entry policyBoth1423k23 23 23 31952 29480 6 1 = true := by decide +kernel

private theorem partBoth1423k23_23_9 : entry policyBoth1423k23 23 23 29480 26787 5 0 = true := by decide +kernel

private theorem partBoth1423k23_23_10 : entry policyBoth1423k23 23 23 26787 20884 5 0 = true := by decide +kernel

private theorem partBoth1423k23_23_11 : entry policyBoth1423k23 23 23 20884 8445 4 0 = true := by decide +kernel

private theorem partBoth1423k23_23_12 : entry policyBoth1423k23 23 23 8445 0 2 0 = true := by decide +kernel

theorem cBoth1423k23_23 : Covers policyBoth1423k23 23 23 :=
  ChainAt.cons partBoth1423k23_23_0 (ChainAt.cons partBoth1423k23_23_1 (ChainAt.cons partBoth1423k23_23_2 (ChainAt.cons partBoth1423k23_23_3 (ChainAt.cons partBoth1423k23_23_4 (ChainAt.cons partBoth1423k23_23_5 (ChainAt.cons partBoth1423k23_23_6 (ChainAt.cons partBoth1423k23_23_7 (ChainAt.cons partBoth1423k23_23_8 (ChainAt.cons partBoth1423k23_23_9 (ChainAt.cons partBoth1423k23_23_10 (ChainAt.cons partBoth1423k23_23_11 (ChainAt.endAt partBoth1423k23_23_12))))))))))))

theorem tableBoth1423k23 : Table policyBoth1423k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1423k23_23⟩

end Conjectures.Erdos272.ShortBound.Reach
