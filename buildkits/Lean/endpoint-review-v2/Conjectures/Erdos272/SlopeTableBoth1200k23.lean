module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1200 through 1229 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1200k23 : Mid.Policy := ⟨1200, 1229, 7, 5, 14318, 96238, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1200k23 : WorstPoint.checkGains 23 55534 1200 30 = true := by decide +kernel

private theorem partBoth1200k23_23_0 : entry policyBoth1200k23 23 23 254000 173984 2 1 = true := by decide +kernel

private theorem partBoth1200k23_23_1 : entry policyBoth1200k23 23 23 173984 121458 3 1 = true := by decide +kernel

private theorem partBoth1200k23_23_2 : entry policyBoth1200k23 23 23 121458 90556 4 1 = true := by decide +kernel

private theorem partBoth1200k23_23_3 : entry policyBoth1200k23 23 23 90556 73887 4 1 = true := by decide +kernel

private theorem partBoth1200k23_23_4 : entry policyBoth1200k23 23 23 73887 59626 5 1 = true := by decide +kernel

private theorem partBoth1200k23_23_5 : entry policyBoth1200k23 23 23 59626 52326 5 1 = true := by decide +kernel

private theorem partBoth1200k23_23_6 : entry policyBoth1200k23 23 23 52326 48184 5 1 = true := by decide +kernel

private theorem partBoth1200k23_23_7 : entry policyBoth1200k23 23 23 48184 45792 5 1 = true := by decide +kernel

private theorem partBoth1200k23_23_8 : entry policyBoth1200k23 23 23 45792 43846 6 1 = true := by decide +kernel

private theorem partBoth1200k23_23_9 : entry policyBoth1200k23 23 23 43846 42714 6 1 = true := by decide +kernel

private theorem partBoth1200k23_23_10 : entry policyBoth1200k23 23 23 42714 41962 5 0 = true := by decide +kernel

private theorem partBoth1200k23_23_11 : entry policyBoth1200k23 23 23 41962 40581 5 0 = true := by decide +kernel

private theorem partBoth1200k23_23_12 : entry policyBoth1200k23 23 23 40581 38263 5 0 = true := by decide +kernel

private theorem partBoth1200k23_23_13 : entry policyBoth1200k23 23 23 38263 34227 5 0 = true := by decide +kernel

private theorem partBoth1200k23_23_14 : entry policyBoth1200k23 23 23 34227 27032 5 0 = true := by decide +kernel

private theorem partBoth1200k23_23_15 : entry policyBoth1200k23 23 23 27032 14215 4 0 = true := by decide +kernel

private theorem partBoth1200k23_23_16 : entry policyBoth1200k23 23 23 14215 4902 2 0 = true := by decide +kernel

private theorem partBoth1200k23_23_17 : entry policyBoth1200k23 23 23 4902 0 1 1 = true := by decide +kernel

theorem cBoth1200k23_23 : Covers policyBoth1200k23 23 23 :=
  ChainAt.cons partBoth1200k23_23_0 (ChainAt.cons partBoth1200k23_23_1 (ChainAt.cons partBoth1200k23_23_2 (ChainAt.cons partBoth1200k23_23_3 (ChainAt.cons partBoth1200k23_23_4 (ChainAt.cons partBoth1200k23_23_5 (ChainAt.cons partBoth1200k23_23_6 (ChainAt.cons partBoth1200k23_23_7 (ChainAt.cons partBoth1200k23_23_8 (ChainAt.cons partBoth1200k23_23_9 (ChainAt.cons partBoth1200k23_23_10 (ChainAt.cons partBoth1200k23_23_11 (ChainAt.cons partBoth1200k23_23_12 (ChainAt.cons partBoth1200k23_23_13 (ChainAt.cons partBoth1200k23_23_14 (ChainAt.cons partBoth1200k23_23_15 (ChainAt.cons partBoth1200k23_23_16 (ChainAt.endAt partBoth1200k23_23_17)))))))))))))))))

theorem tableBoth1200k23 : Table policyBoth1200k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1200k23_23⟩

end Conjectures.Erdos272.ShortBound.Slope
