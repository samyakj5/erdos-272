module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1320 through 1392 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1320k25 : Mid.Policy := ⟨1320, 1392, 0, 0, 13418, 96119, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1320k25 : WorstPoint.checkGains 25 61547 1320 73 = true := by decide +kernel

private theorem partBoth1320k25_25_0 : entry policyBoth1320k25 25 25 254000 193575 2 1 = true := by decide +kernel

private theorem partBoth1320k25_25_1 : entry policyBoth1320k25 25 25 193575 139700 3 1 = true := by decide +kernel

private theorem partBoth1320k25_25_2 : entry policyBoth1320k25 25 25 139700 110780 4 1 = true := by decide +kernel

private theorem partBoth1320k25_25_3 : entry policyBoth1320k25 25 25 110780 84417 5 1 = true := by decide +kernel

private theorem partBoth1320k25_25_4 : entry policyBoth1320k25 25 25 84417 73859 5 1 = true := by decide +kernel

private theorem partBoth1320k25_25_5 : entry policyBoth1320k25 25 25 73859 66123 6 1 = true := by decide +kernel

private theorem partBoth1320k25_25_6 : entry policyBoth1320k25 25 25 66123 62206 6 1 = true := by decide +kernel

private theorem partBoth1320k25_25_7 : entry policyBoth1320k25 25 25 62206 60063 6 1 = true := by decide +kernel

private theorem partBoth1320k25_25_8 : entry policyBoth1320k25 25 25 60063 58692 6 1 = true := by decide +kernel

private theorem partBoth1320k25_25_9 : entry policyBoth1320k25 25 25 58692 57951 6 1 = true := by decide +kernel

private theorem partBoth1320k25_25_10 : entry policyBoth1320k25 25 25 57951 57606 6 1 = true := by decide +kernel

private theorem partBoth1320k25_25_11 : entry policyBoth1320k25 25 25 57606 57463 6 1 = true := by decide +kernel

private theorem partBoth1320k25_25_12 : entry policyBoth1320k25 25 25 57463 57328 6 0 = true := by decide +kernel

private theorem partBoth1320k25_25_13 : entry policyBoth1320k25 25 25 57328 57151 6 0 = true := by decide +kernel

private theorem partBoth1320k25_25_14 : entry policyBoth1320k25 25 25 57151 56955 5 0 = true := by decide +kernel

private theorem partBoth1320k25_25_15 : entry policyBoth1320k25 25 25 56955 56676 5 0 = true := by decide +kernel

private theorem partBoth1320k25_25_16 : entry policyBoth1320k25 25 25 56676 56150 5 0 = true := by decide +kernel

private theorem partBoth1320k25_25_17 : entry policyBoth1320k25 25 25 56150 55388 5 0 = true := by decide +kernel

private theorem partBoth1320k25_25_18 : entry policyBoth1320k25 25 25 55388 54290 5 0 = true := by decide +kernel

private theorem partBoth1320k25_25_19 : entry policyBoth1320k25 25 25 54290 52565 5 0 = true := by decide +kernel

private theorem partBoth1320k25_25_20 : entry policyBoth1320k25 25 25 52565 49839 5 0 = true := by decide +kernel

private theorem partBoth1320k25_25_21 : entry policyBoth1320k25 25 25 49839 45667 5 0 = true := by decide +kernel

private theorem partBoth1320k25_25_22 : entry policyBoth1320k25 25 25 45667 38971 5 0 = true := by decide +kernel

private theorem partBoth1320k25_25_23 : entry policyBoth1320k25 25 25 38971 28107 5 0 = true := by decide +kernel

private theorem partBoth1320k25_25_24 : entry policyBoth1320k25 25 25 28107 11467 4 0 = true := by decide +kernel

private theorem partBoth1320k25_25_25 : entry policyBoth1320k25 25 25 11467 0 2 0 = true := by decide +kernel

theorem cBoth1320k25_25 : Covers policyBoth1320k25 25 25 :=
  ChainAt.cons partBoth1320k25_25_0 (ChainAt.cons partBoth1320k25_25_1 (ChainAt.cons partBoth1320k25_25_2 (ChainAt.cons partBoth1320k25_25_3 (ChainAt.cons partBoth1320k25_25_4 (ChainAt.cons partBoth1320k25_25_5 (ChainAt.cons partBoth1320k25_25_6 (ChainAt.cons partBoth1320k25_25_7 (ChainAt.cons partBoth1320k25_25_8 (ChainAt.cons partBoth1320k25_25_9 (ChainAt.cons partBoth1320k25_25_10 (ChainAt.cons partBoth1320k25_25_11 (ChainAt.cons partBoth1320k25_25_12 (ChainAt.cons partBoth1320k25_25_13 (ChainAt.cons partBoth1320k25_25_14 (ChainAt.cons partBoth1320k25_25_15 (ChainAt.cons partBoth1320k25_25_16 (ChainAt.cons partBoth1320k25_25_17 (ChainAt.cons partBoth1320k25_25_18 (ChainAt.cons partBoth1320k25_25_19 (ChainAt.cons partBoth1320k25_25_20 (ChainAt.cons partBoth1320k25_25_21 (ChainAt.cons partBoth1320k25_25_22 (ChainAt.cons partBoth1320k25_25_23 (ChainAt.cons partBoth1320k25_25_24 (ChainAt.endAt partBoth1320k25_25_25)))))))))))))))))))))))))

theorem tableBoth1320k25 : Table policyBoth1320k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1320k25_25⟩

end Conjectures.Erdos272.ShortBound.Reach
