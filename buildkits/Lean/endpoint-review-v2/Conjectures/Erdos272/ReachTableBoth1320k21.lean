module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1320 through 1374 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1320k21 : Mid.Policy := ⟨1320, 1374, 0, 0, 13377, 94740, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1320k21 : WorstPoint.checkGains 21 53236 1320 55 = true := by decide +kernel

private theorem partBoth1320k21_21_0 : entry policyBoth1320k21 21 21 254000 240109 1 1 = true := by decide +kernel

private theorem partBoth1320k21_21_1 : entry policyBoth1320k21 21 21 240109 133628 2 1 = true := by decide +kernel

private theorem partBoth1320k21_21_2 : entry policyBoth1320k21 21 21 133628 98518 3 1 = true := by decide +kernel

private theorem partBoth1320k21_21_3 : entry policyBoth1320k21 21 21 98518 79363 3 1 = true := by decide +kernel

private theorem partBoth1320k21_21_4 : entry policyBoth1320k21 21 21 79363 60704 4 1 = true := by decide +kernel

private theorem partBoth1320k21_21_5 : entry policyBoth1320k21 21 21 60704 52075 4 1 = true := by decide +kernel

private theorem partBoth1320k21_21_6 : entry policyBoth1320k21 21 21 52075 44837 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_7 : entry policyBoth1320k21 21 21 44837 39946 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_8 : entry policyBoth1320k21 21 21 39946 36623 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_9 : entry policyBoth1320k21 21 21 36623 34074 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_10 : entry policyBoth1320k21 21 21 34074 32195 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_11 : entry policyBoth1320k21 21 21 32195 30767 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_12 : entry policyBoth1320k21 21 21 30767 29671 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_13 : entry policyBoth1320k21 21 21 29671 28957 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_14 : entry policyBoth1320k21 21 21 28957 28152 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_15 : entry policyBoth1320k21 21 21 28152 27088 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_16 : entry policyBoth1320k21 21 21 27088 26402 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_17 : entry policyBoth1320k21 21 21 26402 25949 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_18 : entry policyBoth1320k21 21 21 25949 25659 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_19 : entry policyBoth1320k21 21 21 25659 25479 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_20 : entry policyBoth1320k21 21 21 25479 25003 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_21 : entry policyBoth1320k21 21 21 25003 24685 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_22 : entry policyBoth1320k21 21 21 24685 23753 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_23 : entry policyBoth1320k21 21 21 23753 23095 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_24 : entry policyBoth1320k21 21 21 23095 22638 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_25 : entry policyBoth1320k21 21 21 22638 21969 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_26 : entry policyBoth1320k21 21 21 21969 21509 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_27 : entry policyBoth1320k21 21 21 21509 21150 5 1 = true := by decide +kernel

private theorem partBoth1320k21_21_28 : entry policyBoth1320k21 21 21 21150 20374 4 0 = true := by decide +kernel

private theorem partBoth1320k21_21_29 : entry policyBoth1320k21 21 21 20374 18386 4 0 = true := by decide +kernel

private theorem partBoth1320k21_21_30 : entry policyBoth1320k21 21 21 18386 12753 4 0 = true := by decide +kernel

private theorem partBoth1320k21_21_31 : entry policyBoth1320k21 21 21 12753 149 3 0 = true := by decide +kernel

private theorem partBoth1320k21_21_32 : entry policyBoth1320k21 21 21 149 0 1 1 = true := by decide +kernel

theorem cBoth1320k21_21 : Covers policyBoth1320k21 21 21 :=
  ChainAt.cons partBoth1320k21_21_0 (ChainAt.cons partBoth1320k21_21_1 (ChainAt.cons partBoth1320k21_21_2 (ChainAt.cons partBoth1320k21_21_3 (ChainAt.cons partBoth1320k21_21_4 (ChainAt.cons partBoth1320k21_21_5 (ChainAt.cons partBoth1320k21_21_6 (ChainAt.cons partBoth1320k21_21_7 (ChainAt.cons partBoth1320k21_21_8 (ChainAt.cons partBoth1320k21_21_9 (ChainAt.cons partBoth1320k21_21_10 (ChainAt.cons partBoth1320k21_21_11 (ChainAt.cons partBoth1320k21_21_12 (ChainAt.cons partBoth1320k21_21_13 (ChainAt.cons partBoth1320k21_21_14 (ChainAt.cons partBoth1320k21_21_15 (ChainAt.cons partBoth1320k21_21_16 (ChainAt.cons partBoth1320k21_21_17 (ChainAt.cons partBoth1320k21_21_18 (ChainAt.cons partBoth1320k21_21_19 (ChainAt.cons partBoth1320k21_21_20 (ChainAt.cons partBoth1320k21_21_21 (ChainAt.cons partBoth1320k21_21_22 (ChainAt.cons partBoth1320k21_21_23 (ChainAt.cons partBoth1320k21_21_24 (ChainAt.cons partBoth1320k21_21_25 (ChainAt.cons partBoth1320k21_21_26 (ChainAt.cons partBoth1320k21_21_27 (ChainAt.cons partBoth1320k21_21_28 (ChainAt.cons partBoth1320k21_21_29 (ChainAt.cons partBoth1320k21_21_30 (ChainAt.cons partBoth1320k21_21_31 (ChainAt.endAt partBoth1320k21_21_32))))))))))))))))))))))))))))))))

theorem tableBoth1320k21 : Table policyBoth1320k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1320k21_21⟩

end Conjectures.Erdos272.ShortBound.Reach
