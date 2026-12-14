module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1320 through 1335 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1320k23 : Mid.Policy := ⟨1320, 1335, 0, 0, 13288, 95802, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1320k23 : WorstPoint.checkGains 23 57546 1320 16 = true := by decide +kernel

private theorem partBoth1320k23_23_0 : entry policyBoth1320k23 23 23 254000 159561 2 1 = true := by decide +kernel

private theorem partBoth1320k23_23_1 : entry policyBoth1320k23 23 23 159561 113641 3 1 = true := by decide +kernel

private theorem partBoth1320k23_23_2 : entry policyBoth1320k23 23 23 113641 81078 4 1 = true := by decide +kernel

private theorem partBoth1320k23_23_3 : entry policyBoth1320k23 23 23 81078 62340 5 1 = true := by decide +kernel

private theorem partBoth1320k23_23_4 : entry policyBoth1320k23 23 23 62340 53405 5 1 = true := by decide +kernel

private theorem partBoth1320k23_23_5 : entry policyBoth1320k23 23 23 53405 48589 5 1 = true := by decide +kernel

private theorem partBoth1320k23_23_6 : entry policyBoth1320k23 23 23 48589 45808 5 1 = true := by decide +kernel

private theorem partBoth1320k23_23_7 : entry policyBoth1320k23 23 23 45808 43351 6 1 = true := by decide +kernel

private theorem partBoth1320k23_23_8 : entry policyBoth1320k23 23 23 43351 41699 6 1 = true := by decide +kernel

private theorem partBoth1320k23_23_9 : entry policyBoth1320k23 23 23 41699 40412 6 1 = true := by decide +kernel

private theorem partBoth1320k23_23_10 : entry policyBoth1320k23 23 23 40412 39711 6 1 = true := by decide +kernel

private theorem partBoth1320k23_23_11 : entry policyBoth1320k23 23 23 39711 39087 6 1 = true := by decide +kernel

private theorem partBoth1320k23_23_12 : entry policyBoth1320k23 23 23 39087 38513 6 1 = true := by decide +kernel

private theorem partBoth1320k23_23_13 : entry policyBoth1320k23 23 23 38513 37962 6 1 = true := by decide +kernel

private theorem partBoth1320k23_23_14 : entry policyBoth1320k23 23 23 37962 37271 5 0 = true := by decide +kernel

private theorem partBoth1320k23_23_15 : entry policyBoth1320k23 23 23 37271 36061 5 0 = true := by decide +kernel

private theorem partBoth1320k23_23_16 : entry policyBoth1320k23 23 23 36061 33903 5 0 = true := by decide +kernel

private theorem partBoth1320k23_23_17 : entry policyBoth1320k23 23 23 33903 29679 5 0 = true := by decide +kernel

private theorem partBoth1320k23_23_18 : entry policyBoth1320k23 23 23 29679 23793 4 0 = true := by decide +kernel

private theorem partBoth1320k23_23_19 : entry policyBoth1320k23 23 23 23793 10583 4 0 = true := by decide +kernel

private theorem partBoth1320k23_23_20 : entry policyBoth1320k23 23 23 10583 0 2 0 = true := by decide +kernel

theorem cBoth1320k23_23 : Covers policyBoth1320k23 23 23 :=
  ChainAt.cons partBoth1320k23_23_0 (ChainAt.cons partBoth1320k23_23_1 (ChainAt.cons partBoth1320k23_23_2 (ChainAt.cons partBoth1320k23_23_3 (ChainAt.cons partBoth1320k23_23_4 (ChainAt.cons partBoth1320k23_23_5 (ChainAt.cons partBoth1320k23_23_6 (ChainAt.cons partBoth1320k23_23_7 (ChainAt.cons partBoth1320k23_23_8 (ChainAt.cons partBoth1320k23_23_9 (ChainAt.cons partBoth1320k23_23_10 (ChainAt.cons partBoth1320k23_23_11 (ChainAt.cons partBoth1320k23_23_12 (ChainAt.cons partBoth1320k23_23_13 (ChainAt.cons partBoth1320k23_23_14 (ChainAt.cons partBoth1320k23_23_15 (ChainAt.cons partBoth1320k23_23_16 (ChainAt.cons partBoth1320k23_23_17 (ChainAt.cons partBoth1320k23_23_18 (ChainAt.cons partBoth1320k23_23_19 (ChainAt.endAt partBoth1320k23_23_20))))))))))))))))))))

theorem tableBoth1320k23 : Table policyBoth1320k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1320k23_23⟩

end Conjectures.Erdos272.ShortBound.Reach
