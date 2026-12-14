module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1156 through 1199 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1156k22 : Mid.Policy := ⟨1156, 1199, 7, 5, 9025, 96092, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1156k22 : WorstPoint.checkGains 22 53602 1156 44 = true := by decide +kernel

private theorem partBoth1156k22_22_0 : entry policyBoth1156k22 22 22 254000 164909 2 1 = true := by decide +kernel

private theorem partBoth1156k22_22_1 : entry policyBoth1156k22 22 22 164909 118177 3 1 = true := by decide +kernel

private theorem partBoth1156k22_22_2 : entry policyBoth1156k22 22 22 118177 87836 4 1 = true := by decide +kernel

private theorem partBoth1156k22_22_3 : entry policyBoth1156k22 22 22 87836 71789 4 1 = true := by decide +kernel

private theorem partBoth1156k22_22_4 : entry policyBoth1156k22 22 22 71789 59599 5 1 = true := by decide +kernel

private theorem partBoth1156k22_22_5 : entry policyBoth1156k22 22 22 59599 52879 5 1 = true := by decide +kernel

private theorem partBoth1156k22_22_6 : entry policyBoth1156k22 22 22 52879 48988 5 1 = true := by decide +kernel

private theorem partBoth1156k22_22_7 : entry policyBoth1156k22 22 22 48988 46651 5 1 = true := by decide +kernel

private theorem partBoth1156k22_22_8 : entry policyBoth1156k22 22 22 46651 45137 5 1 = true := by decide +kernel

private theorem partBoth1156k22_22_9 : entry policyBoth1156k22 22 22 45137 44191 5 1 = true := by decide +kernel

private theorem partBoth1156k22_22_10 : entry policyBoth1156k22 22 22 44191 43177 5 0 = true := by decide +kernel

private theorem partBoth1156k22_22_11 : entry policyBoth1156k22 22 22 43177 41320 5 0 = true := by decide +kernel

private theorem partBoth1156k22_22_12 : entry policyBoth1156k22 22 22 41320 37976 5 0 = true := by decide +kernel

private theorem partBoth1156k22_22_13 : entry policyBoth1156k22 22 22 37976 31914 5 0 = true := by decide +kernel

private theorem partBoth1156k22_22_14 : entry policyBoth1156k22 22 22 31914 22618 4 0 = true := by decide +kernel

private theorem partBoth1156k22_22_15 : entry policyBoth1156k22 22 22 22618 1914 4 0 = true := by decide +kernel

private theorem partBoth1156k22_22_16 : entry policyBoth1156k22 22 22 1914 0 1 1 = true := by decide +kernel

theorem cBoth1156k22_22 : Covers policyBoth1156k22 22 22 :=
  ChainAt.cons partBoth1156k22_22_0 (ChainAt.cons partBoth1156k22_22_1 (ChainAt.cons partBoth1156k22_22_2 (ChainAt.cons partBoth1156k22_22_3 (ChainAt.cons partBoth1156k22_22_4 (ChainAt.cons partBoth1156k22_22_5 (ChainAt.cons partBoth1156k22_22_6 (ChainAt.cons partBoth1156k22_22_7 (ChainAt.cons partBoth1156k22_22_8 (ChainAt.cons partBoth1156k22_22_9 (ChainAt.cons partBoth1156k22_22_10 (ChainAt.cons partBoth1156k22_22_11 (ChainAt.cons partBoth1156k22_22_12 (ChainAt.cons partBoth1156k22_22_13 (ChainAt.cons partBoth1156k22_22_14 (ChainAt.cons partBoth1156k22_22_15 (ChainAt.endAt partBoth1156k22_22_16))))))))))))))))

theorem tableBoth1156k22 : Table policyBoth1156k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1156k22_22⟩

end Conjectures.Erdos272.ShortBound.Ascent
