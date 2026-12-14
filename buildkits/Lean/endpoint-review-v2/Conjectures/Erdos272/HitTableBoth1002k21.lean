module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1002 through 1005 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1002k21 : Mid.Policy := ⟨1002, 1005, 8, 5, 7064, 97050, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1002k21 : WorstPoint.checkGains 21 49624 1002 4 = true := by decide +kernel

private theorem partBoth1002k21_21_0 : entry policyBoth1002k21 21 21 254000 180517 2 1 = true := by decide +kernel

private theorem partBoth1002k21_21_1 : entry policyBoth1002k21 21 21 180517 130211 3 1 = true := by decide +kernel

private theorem partBoth1002k21_21_2 : entry policyBoth1002k21 21 21 130211 110738 4 1 = true := by decide +kernel

private theorem partBoth1002k21_21_3 : entry policyBoth1002k21 21 21 110738 93864 4 1 = true := by decide +kernel

private theorem partBoth1002k21_21_4 : entry policyBoth1002k21 21 21 93864 74501 5 999 = true := by decide +kernel

private theorem partBoth1002k21_21_5 : entry policyBoth1002k21 21 21 74501 64670 5 999 = true := by decide +kernel

private theorem partBoth1002k21_21_6 : entry policyBoth1002k21 21 21 64670 58922 5 999 = true := by decide +kernel

private theorem partBoth1002k21_21_7 : entry policyBoth1002k21 21 21 58922 55650 5 999 = true := by decide +kernel

private theorem partBoth1002k21_21_8 : entry policyBoth1002k21 21 21 55650 53558 5 999 = true := by decide +kernel

private theorem partBoth1002k21_21_9 : entry policyBoth1002k21 21 21 53558 52402 5 999 = true := by decide +kernel

private theorem partBoth1002k21_21_10 : entry policyBoth1002k21 21 21 52402 51701 5 999 = true := by decide +kernel

private theorem partBoth1002k21_21_11 : entry policyBoth1002k21 21 21 51701 51161 5 999 = true := by decide +kernel

private theorem partBoth1002k21_21_12 : entry policyBoth1002k21 21 21 51161 50832 5 999 = true := by decide +kernel

private theorem partBoth1002k21_21_13 : entry policyBoth1002k21 21 21 50832 50550 5 999 = true := by decide +kernel

private theorem partBoth1002k21_21_14 : entry policyBoth1002k21 21 21 50550 50238 5 0 = true := by decide +kernel

private theorem partBoth1002k21_21_15 : entry policyBoth1002k21 21 21 50238 49703 5 0 = true := by decide +kernel

private theorem partBoth1002k21_21_16 : entry policyBoth1002k21 21 21 49703 48812 5 0 = true := by decide +kernel

private theorem partBoth1002k21_21_17 : entry policyBoth1002k21 21 21 48812 47327 5 0 = true := by decide +kernel

private theorem partBoth1002k21_21_18 : entry policyBoth1002k21 21 21 47327 44829 5 0 = true := by decide +kernel

private theorem partBoth1002k21_21_19 : entry policyBoth1002k21 21 21 44829 40294 5 0 = true := by decide +kernel

private theorem partBoth1002k21_21_20 : entry policyBoth1002k21 21 21 40294 34009 4 0 = true := by decide +kernel

private theorem partBoth1002k21_21_21 : entry policyBoth1002k21 21 21 34009 21812 4 0 = true := by decide +kernel

private theorem partBoth1002k21_21_22 : entry policyBoth1002k21 21 21 21812 2148 3 0 = true := by decide +kernel

private theorem partBoth1002k21_21_23 : entry policyBoth1002k21 21 21 2148 0 1 1 = true := by decide +kernel

theorem cBoth1002k21_21 : Covers policyBoth1002k21 21 21 :=
  ChainAt.cons partBoth1002k21_21_0 (ChainAt.cons partBoth1002k21_21_1 (ChainAt.cons partBoth1002k21_21_2 (ChainAt.cons partBoth1002k21_21_3 (ChainAt.cons partBoth1002k21_21_4 (ChainAt.cons partBoth1002k21_21_5 (ChainAt.cons partBoth1002k21_21_6 (ChainAt.cons partBoth1002k21_21_7 (ChainAt.cons partBoth1002k21_21_8 (ChainAt.cons partBoth1002k21_21_9 (ChainAt.cons partBoth1002k21_21_10 (ChainAt.cons partBoth1002k21_21_11 (ChainAt.cons partBoth1002k21_21_12 (ChainAt.cons partBoth1002k21_21_13 (ChainAt.cons partBoth1002k21_21_14 (ChainAt.cons partBoth1002k21_21_15 (ChainAt.cons partBoth1002k21_21_16 (ChainAt.cons partBoth1002k21_21_17 (ChainAt.cons partBoth1002k21_21_18 (ChainAt.cons partBoth1002k21_21_19 (ChainAt.cons partBoth1002k21_21_20 (ChainAt.cons partBoth1002k21_21_21 (ChainAt.cons partBoth1002k21_21_22 (ChainAt.endAt partBoth1002k21_21_23)))))))))))))))))))))))

theorem tableBoth1002k21 : Table policyBoth1002k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1002k21_21⟩

end Conjectures.Erdos272.ShortBound.HitCheck
