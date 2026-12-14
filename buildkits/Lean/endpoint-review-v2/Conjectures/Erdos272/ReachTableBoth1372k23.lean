module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1372 through 1422 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1372k23 : Mid.Policy := ⟨1372, 1422, 0, 0, 12977, 95314, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1372k23 : WorstPoint.checkGains 23 58183 1372 51 = true := by decide +kernel

private theorem partBoth1372k23_23_0 : entry policyBoth1372k23 23 23 254000 153074 2 1 = true := by decide +kernel

private theorem partBoth1372k23_23_1 : entry policyBoth1372k23 23 23 153074 109399 3 1 = true := by decide +kernel

private theorem partBoth1372k23_23_2 : entry policyBoth1372k23 23 23 109399 76720 4 1 = true := by decide +kernel

private theorem partBoth1372k23_23_3 : entry policyBoth1372k23 23 23 76720 58413 5 1 = true := by decide +kernel

private theorem partBoth1372k23_23_4 : entry policyBoth1372k23 23 23 58413 49225 5 1 = true := by decide +kernel

private theorem partBoth1372k23_23_5 : entry policyBoth1372k23 23 23 49225 44122 5 1 = true := by decide +kernel

private theorem partBoth1372k23_23_6 : entry policyBoth1372k23 23 23 44122 40887 5 1 = true := by decide +kernel

private theorem partBoth1372k23_23_7 : entry policyBoth1372k23 23 23 40887 38302 6 1 = true := by decide +kernel

private theorem partBoth1372k23_23_8 : entry policyBoth1372k23 23 23 38302 36463 6 1 = true := by decide +kernel

private theorem partBoth1372k23_23_9 : entry policyBoth1372k23 23 23 36463 34741 6 1 = true := by decide +kernel

private theorem partBoth1372k23_23_10 : entry policyBoth1372k23 23 23 34741 33676 6 1 = true := by decide +kernel

private theorem partBoth1372k23_23_11 : entry policyBoth1372k23 23 23 33676 32905 5 0 = true := by decide +kernel

private theorem partBoth1372k23_23_12 : entry policyBoth1372k23 23 23 32905 31316 5 0 = true := by decide +kernel

private theorem partBoth1372k23_23_13 : entry policyBoth1372k23 23 23 31316 28068 5 0 = true := by decide +kernel

private theorem partBoth1372k23_23_14 : entry policyBoth1372k23 23 23 28068 21370 5 0 = true := by decide +kernel

private theorem partBoth1372k23_23_15 : entry policyBoth1372k23 23 23 21370 7541 4 0 = true := by decide +kernel

private theorem partBoth1372k23_23_16 : entry policyBoth1372k23 23 23 7541 0 2 0 = true := by decide +kernel

theorem cBoth1372k23_23 : Covers policyBoth1372k23 23 23 :=
  ChainAt.cons partBoth1372k23_23_0 (ChainAt.cons partBoth1372k23_23_1 (ChainAt.cons partBoth1372k23_23_2 (ChainAt.cons partBoth1372k23_23_3 (ChainAt.cons partBoth1372k23_23_4 (ChainAt.cons partBoth1372k23_23_5 (ChainAt.cons partBoth1372k23_23_6 (ChainAt.cons partBoth1372k23_23_7 (ChainAt.cons partBoth1372k23_23_8 (ChainAt.cons partBoth1372k23_23_9 (ChainAt.cons partBoth1372k23_23_10 (ChainAt.cons partBoth1372k23_23_11 (ChainAt.cons partBoth1372k23_23_12 (ChainAt.cons partBoth1372k23_23_13 (ChainAt.cons partBoth1372k23_23_14 (ChainAt.cons partBoth1372k23_23_15 (ChainAt.endAt partBoth1372k23_23_16))))))))))))))))

theorem tableBoth1372k23 : Table policyBoth1372k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1372k23_23⟩

end Conjectures.Erdos272.ShortBound.Reach
