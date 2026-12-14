module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1375 through 1499 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1375k21 : Mid.Policy := ⟨1375, 1499, 0, 0, 13116, 94104, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1375k21 : WorstPoint.checkGains 21 53796 1375 125 = true := by decide +kernel

private theorem partBoth1375k21_21_0 : entry policyBoth1375k21 21 21 254000 227351 1 1 = true := by decide +kernel

private theorem partBoth1375k21_21_1 : entry policyBoth1375k21 21 21 227351 129498 2 1 = true := by decide +kernel

private theorem partBoth1375k21_21_2 : entry policyBoth1375k21 21 21 129498 96977 3 1 = true := by decide +kernel

private theorem partBoth1375k21_21_3 : entry policyBoth1375k21 21 21 96977 77084 3 1 = true := by decide +kernel

private theorem partBoth1375k21_21_4 : entry policyBoth1375k21 21 21 77084 59596 4 1 = true := by decide +kernel

private theorem partBoth1375k21_21_5 : entry policyBoth1375k21 21 21 59596 50787 4 1 = true := by decide +kernel

private theorem partBoth1375k21_21_6 : entry policyBoth1375k21 21 21 50787 46007 4 1 = true := by decide +kernel

private theorem partBoth1375k21_21_7 : entry policyBoth1375k21 21 21 46007 40981 5 1 = true := by decide +kernel

private theorem partBoth1375k21_21_8 : entry policyBoth1375k21 21 21 40981 37178 5 1 = true := by decide +kernel

private theorem partBoth1375k21_21_9 : entry policyBoth1375k21 21 21 37178 34315 5 1 = true := by decide +kernel

private theorem partBoth1375k21_21_10 : entry policyBoth1375k21 21 21 34315 31982 5 1 = true := by decide +kernel

private theorem partBoth1375k21_21_11 : entry policyBoth1375k21 21 21 31982 30304 5 1 = true := by decide +kernel

private theorem partBoth1375k21_21_12 : entry policyBoth1375k21 21 21 30304 28872 5 1 = true := by decide +kernel

private theorem partBoth1375k21_21_13 : entry policyBoth1375k21 21 21 28872 27756 5 1 = true := by decide +kernel

private theorem partBoth1375k21_21_14 : entry policyBoth1375k21 21 21 27756 27047 5 1 = true := by decide +kernel

private theorem partBoth1375k21_21_15 : entry policyBoth1375k21 21 21 27047 25884 5 1 = true := by decide +kernel

private theorem partBoth1375k21_21_16 : entry policyBoth1375k21 21 21 25884 24420 5 1 = true := by decide +kernel

private theorem partBoth1375k21_21_17 : entry policyBoth1375k21 21 21 24420 23375 5 1 = true := by decide +kernel

private theorem partBoth1375k21_21_18 : entry policyBoth1375k21 21 21 23375 22304 5 1 = true := by decide +kernel

private theorem partBoth1375k21_21_19 : entry policyBoth1375k21 21 21 22304 20789 5 1 = true := by decide +kernel

private theorem partBoth1375k21_21_20 : entry policyBoth1375k21 21 21 20789 19327 5 1 = true := by decide +kernel

private theorem partBoth1375k21_21_21 : entry policyBoth1375k21 21 21 19327 17474 5 1 = true := by decide +kernel

private theorem partBoth1375k21_21_22 : entry policyBoth1375k21 21 21 17474 14840 4 0 = true := by decide +kernel

private theorem partBoth1375k21_21_23 : entry policyBoth1375k21 21 21 14840 6387 4 0 = true := by decide +kernel

private theorem partBoth1375k21_21_24 : entry policyBoth1375k21 21 21 6387 0 2 0 = true := by decide +kernel

theorem cBoth1375k21_21 : Covers policyBoth1375k21 21 21 :=
  ChainAt.cons partBoth1375k21_21_0 (ChainAt.cons partBoth1375k21_21_1 (ChainAt.cons partBoth1375k21_21_2 (ChainAt.cons partBoth1375k21_21_3 (ChainAt.cons partBoth1375k21_21_4 (ChainAt.cons partBoth1375k21_21_5 (ChainAt.cons partBoth1375k21_21_6 (ChainAt.cons partBoth1375k21_21_7 (ChainAt.cons partBoth1375k21_21_8 (ChainAt.cons partBoth1375k21_21_9 (ChainAt.cons partBoth1375k21_21_10 (ChainAt.cons partBoth1375k21_21_11 (ChainAt.cons partBoth1375k21_21_12 (ChainAt.cons partBoth1375k21_21_13 (ChainAt.cons partBoth1375k21_21_14 (ChainAt.cons partBoth1375k21_21_15 (ChainAt.cons partBoth1375k21_21_16 (ChainAt.cons partBoth1375k21_21_17 (ChainAt.cons partBoth1375k21_21_18 (ChainAt.cons partBoth1375k21_21_19 (ChainAt.cons partBoth1375k21_21_20 (ChainAt.cons partBoth1375k21_21_21 (ChainAt.cons partBoth1375k21_21_22 (ChainAt.cons partBoth1375k21_21_23 (ChainAt.endAt partBoth1375k21_21_24))))))))))))))))))))))))

theorem tableBoth1375k21 : Table policyBoth1375k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1375k21_21⟩

end Conjectures.Erdos272.ShortBound.Reach
