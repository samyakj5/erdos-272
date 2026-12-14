module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1336 through 1371 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1336k23 : Mid.Policy := ⟨1336, 1371, 0, 0, 13213, 95615, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1336k23 : WorstPoint.checkGains 23 57929 1336 36 = true := by decide +kernel

private theorem partBoth1336k23_23_0 : entry policyBoth1336k23 23 23 254000 157975 2 1 = true := by decide +kernel

private theorem partBoth1336k23_23_1 : entry policyBoth1336k23 23 23 157975 112844 3 1 = true := by decide +kernel

private theorem partBoth1336k23_23_2 : entry policyBoth1336k23 23 23 112844 80395 4 1 = true := by decide +kernel

private theorem partBoth1336k23_23_3 : entry policyBoth1336k23 23 23 80395 61876 5 1 = true := by decide +kernel

private theorem partBoth1336k23_23_4 : entry policyBoth1336k23 23 23 61876 52923 5 1 = true := by decide +kernel

private theorem partBoth1336k23_23_5 : entry policyBoth1336k23 23 23 52923 47819 5 1 = true := by decide +kernel

private theorem partBoth1336k23_23_6 : entry policyBoth1336k23 23 23 47819 44884 5 1 = true := by decide +kernel

private theorem partBoth1336k23_23_7 : entry policyBoth1336k23 23 23 44884 42551 6 1 = true := by decide +kernel

private theorem partBoth1336k23_23_8 : entry policyBoth1336k23 23 23 42551 40980 6 1 = true := by decide +kernel

private theorem partBoth1336k23_23_9 : entry policyBoth1336k23 23 23 40980 39725 6 1 = true := by decide +kernel

private theorem partBoth1336k23_23_10 : entry policyBoth1336k23 23 23 39725 38995 6 1 = true := by decide +kernel

private theorem partBoth1336k23_23_11 : entry policyBoth1336k23 23 23 38995 38351 6 1 = true := by decide +kernel

private theorem partBoth1336k23_23_12 : entry policyBoth1336k23 23 23 38351 37786 6 1 = true := by decide +kernel

private theorem partBoth1336k23_23_13 : entry policyBoth1336k23 23 23 37786 37222 6 1 = true := by decide +kernel

private theorem partBoth1336k23_23_14 : entry policyBoth1336k23 23 23 37222 36900 6 1 = true := by decide +kernel

private theorem partBoth1336k23_23_15 : entry policyBoth1336k23 23 23 36900 36715 6 1 = true := by decide +kernel

private theorem partBoth1336k23_23_16 : entry policyBoth1336k23 23 23 36715 36602 6 1 = true := by decide +kernel

private theorem partBoth1336k23_23_17 : entry policyBoth1336k23 23 23 36602 36485 5 0 = true := by decide +kernel

private theorem partBoth1336k23_23_18 : entry policyBoth1336k23 23 23 36485 36282 5 0 = true := by decide +kernel

private theorem partBoth1336k23_23_19 : entry policyBoth1336k23 23 23 36282 35936 5 0 = true := by decide +kernel

private theorem partBoth1336k23_23_20 : entry policyBoth1336k23 23 23 35936 35327 5 0 = true := by decide +kernel

private theorem partBoth1336k23_23_21 : entry policyBoth1336k23 23 23 35327 34243 5 0 = true := by decide +kernel

private theorem partBoth1336k23_23_22 : entry policyBoth1336k23 23 23 34243 32123 5 0 = true := by decide +kernel

private theorem partBoth1336k23_23_23 : entry policyBoth1336k23 23 23 32123 28028 5 0 = true := by decide +kernel

private theorem partBoth1336k23_23_24 : entry policyBoth1336k23 23 23 28028 21666 4 0 = true := by decide +kernel

private theorem partBoth1336k23_23_25 : entry policyBoth1336k23 23 23 21666 6800 4 0 = true := by decide +kernel

private theorem partBoth1336k23_23_26 : entry policyBoth1336k23 23 23 6800 0 2 0 = true := by decide +kernel

theorem cBoth1336k23_23 : Covers policyBoth1336k23 23 23 :=
  ChainAt.cons partBoth1336k23_23_0 (ChainAt.cons partBoth1336k23_23_1 (ChainAt.cons partBoth1336k23_23_2 (ChainAt.cons partBoth1336k23_23_3 (ChainAt.cons partBoth1336k23_23_4 (ChainAt.cons partBoth1336k23_23_5 (ChainAt.cons partBoth1336k23_23_6 (ChainAt.cons partBoth1336k23_23_7 (ChainAt.cons partBoth1336k23_23_8 (ChainAt.cons partBoth1336k23_23_9 (ChainAt.cons partBoth1336k23_23_10 (ChainAt.cons partBoth1336k23_23_11 (ChainAt.cons partBoth1336k23_23_12 (ChainAt.cons partBoth1336k23_23_13 (ChainAt.cons partBoth1336k23_23_14 (ChainAt.cons partBoth1336k23_23_15 (ChainAt.cons partBoth1336k23_23_16 (ChainAt.cons partBoth1336k23_23_17 (ChainAt.cons partBoth1336k23_23_18 (ChainAt.cons partBoth1336k23_23_19 (ChainAt.cons partBoth1336k23_23_20 (ChainAt.cons partBoth1336k23_23_21 (ChainAt.cons partBoth1336k23_23_22 (ChainAt.cons partBoth1336k23_23_23 (ChainAt.cons partBoth1336k23_23_24 (ChainAt.cons partBoth1336k23_23_25 (ChainAt.endAt partBoth1336k23_23_26))))))))))))))))))))))))))

theorem tableBoth1336k23 : Table policyBoth1336k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1336k23_23⟩

end Conjectures.Erdos272.ShortBound.Reach
