module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1230 through 1279 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1230k23 : Mid.Policy := ⟨1230, 1279, 7, 5, 14110, 95998, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1230k23 : WorstPoint.checkGains 23 56353 1230 50 = true := by decide +kernel

private theorem partBoth1230k23_23_0 : entry policyBoth1230k23 23 23 254000 168981 2 1 = true := by decide +kernel

private theorem partBoth1230k23_23_1 : entry policyBoth1230k23 23 23 168981 118282 3 1 = true := by decide +kernel

private theorem partBoth1230k23_23_2 : entry policyBoth1230k23 23 23 118282 86089 4 1 = true := by decide +kernel

private theorem partBoth1230k23_23_3 : entry policyBoth1230k23 23 23 86089 70104 4 1 = true := by decide +kernel

private theorem partBoth1230k23_23_4 : entry policyBoth1230k23 23 23 70104 56208 5 1 = true := by decide +kernel

private theorem partBoth1230k23_23_5 : entry policyBoth1230k23 23 23 56208 48741 5 1 = true := by decide +kernel

private theorem partBoth1230k23_23_6 : entry policyBoth1230k23 23 23 48741 44522 5 1 = true := by decide +kernel

private theorem partBoth1230k23_23_7 : entry policyBoth1230k23 23 23 44522 42010 5 1 = true := by decide +kernel

private theorem partBoth1230k23_23_8 : entry policyBoth1230k23 23 23 42010 40697 5 1 = true := by decide +kernel

private theorem partBoth1230k23_23_9 : entry policyBoth1230k23 23 23 40697 39224 6 1 = true := by decide +kernel

private theorem partBoth1230k23_23_10 : entry policyBoth1230k23 23 23 39224 37980 5 0 = true := by decide +kernel

private theorem partBoth1230k23_23_11 : entry policyBoth1230k23 23 23 37980 35787 5 0 = true := by decide +kernel

private theorem partBoth1230k23_23_12 : entry policyBoth1230k23 23 23 35787 31701 5 0 = true := by decide +kernel

private theorem partBoth1230k23_23_13 : entry policyBoth1230k23 23 23 31701 26056 4 0 = true := by decide +kernel

private theorem partBoth1230k23_23_14 : entry policyBoth1230k23 23 23 26056 13912 4 0 = true := by decide +kernel

private theorem partBoth1230k23_23_15 : entry policyBoth1230k23 23 23 13912 6408 2 0 = true := by decide +kernel

private theorem partBoth1230k23_23_16 : entry policyBoth1230k23 23 23 6408 0 2 0 = true := by decide +kernel

theorem cBoth1230k23_23 : Covers policyBoth1230k23 23 23 :=
  ChainAt.cons partBoth1230k23_23_0 (ChainAt.cons partBoth1230k23_23_1 (ChainAt.cons partBoth1230k23_23_2 (ChainAt.cons partBoth1230k23_23_3 (ChainAt.cons partBoth1230k23_23_4 (ChainAt.cons partBoth1230k23_23_5 (ChainAt.cons partBoth1230k23_23_6 (ChainAt.cons partBoth1230k23_23_7 (ChainAt.cons partBoth1230k23_23_8 (ChainAt.cons partBoth1230k23_23_9 (ChainAt.cons partBoth1230k23_23_10 (ChainAt.cons partBoth1230k23_23_11 (ChainAt.cons partBoth1230k23_23_12 (ChainAt.cons partBoth1230k23_23_13 (ChainAt.cons partBoth1230k23_23_14 (ChainAt.cons partBoth1230k23_23_15 (ChainAt.endAt partBoth1230k23_23_16))))))))))))))))

theorem tableBoth1230k23 : Table policyBoth1230k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1230k23_23⟩

end Conjectures.Erdos272.ShortBound.Slope
