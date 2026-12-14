module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1129 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1100k23 : Mid.Policy := ⟨1100, 1129, 7, 5, 9651, 97030, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1100k23 : WorstPoint.checkGains 23 55012 1100 30 = true := by decide +kernel

private theorem partBoth1100k23_23_0 : entry policyBoth1100k23 23 23 254000 192899 2 1 = true := by decide +kernel

private theorem partBoth1100k23_23_1 : entry policyBoth1100k23 23 23 192899 138841 3 1 = true := by decide +kernel

private theorem partBoth1100k23_23_2 : entry policyBoth1100k23 23 23 138841 111892 4 1 = true := by decide +kernel

private theorem partBoth1100k23_23_3 : entry policyBoth1100k23 23 23 111892 88160 5 1 = true := by decide +kernel

private theorem partBoth1100k23_23_4 : entry policyBoth1100k23 23 23 88160 75169 5 1 = true := by decide +kernel

private theorem partBoth1100k23_23_5 : entry policyBoth1100k23 23 23 75169 69134 5 1 = true := by decide +kernel

private theorem partBoth1100k23_23_6 : entry policyBoth1100k23 23 23 69134 66120 5 1 = true := by decide +kernel

private theorem partBoth1100k23_23_7 : entry policyBoth1100k23 23 23 66120 64433 5 1 = true := by decide +kernel

private theorem partBoth1100k23_23_8 : entry policyBoth1100k23 23 23 64433 63578 5 1 = true := by decide +kernel

private theorem partBoth1100k23_23_9 : entry policyBoth1100k23 23 23 63578 62661 5 0 = true := by decide +kernel

private theorem partBoth1100k23_23_10 : entry policyBoth1100k23 23 23 62661 61250 5 0 = true := by decide +kernel

private theorem partBoth1100k23_23_11 : entry policyBoth1100k23 23 23 61250 59167 5 0 = true := by decide +kernel

private theorem partBoth1100k23_23_12 : entry policyBoth1100k23 23 23 59167 55913 5 0 = true := by decide +kernel

private theorem partBoth1100k23_23_13 : entry policyBoth1100k23 23 23 55913 51000 5 0 = true := by decide +kernel

private theorem partBoth1100k23_23_14 : entry policyBoth1100k23 23 23 51000 43272 5 0 = true := by decide +kernel

private theorem partBoth1100k23_23_15 : entry policyBoth1100k23 23 23 43272 33835 4 0 = true := by decide +kernel

private theorem partBoth1100k23_23_16 : entry policyBoth1100k23 23 23 33835 16680 4 0 = true := by decide +kernel

private theorem partBoth1100k23_23_17 : entry policyBoth1100k23 23 23 16680 4204 2 0 = true := by decide +kernel

private theorem partBoth1100k23_23_18 : entry policyBoth1100k23 23 23 4204 0 1 1 = true := by decide +kernel

theorem cBoth1100k23_23 : Covers policyBoth1100k23 23 23 :=
  ChainAt.cons partBoth1100k23_23_0 (ChainAt.cons partBoth1100k23_23_1 (ChainAt.cons partBoth1100k23_23_2 (ChainAt.cons partBoth1100k23_23_3 (ChainAt.cons partBoth1100k23_23_4 (ChainAt.cons partBoth1100k23_23_5 (ChainAt.cons partBoth1100k23_23_6 (ChainAt.cons partBoth1100k23_23_7 (ChainAt.cons partBoth1100k23_23_8 (ChainAt.cons partBoth1100k23_23_9 (ChainAt.cons partBoth1100k23_23_10 (ChainAt.cons partBoth1100k23_23_11 (ChainAt.cons partBoth1100k23_23_12 (ChainAt.cons partBoth1100k23_23_13 (ChainAt.cons partBoth1100k23_23_14 (ChainAt.cons partBoth1100k23_23_15 (ChainAt.cons partBoth1100k23_23_16 (ChainAt.cons partBoth1100k23_23_17 (ChainAt.endAt partBoth1100k23_23_18))))))))))))))))))

theorem tableBoth1100k23 : Table policyBoth1100k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1100k23_23⟩

end Conjectures.Erdos272.ShortBound.Ascent
