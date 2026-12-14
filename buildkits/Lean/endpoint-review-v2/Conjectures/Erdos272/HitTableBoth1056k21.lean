module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1056 through 1094 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1056k21 : Mid.Policy := ⟨1056, 1094, 8, 5, 6798, 96165, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1056k21 : WorstPoint.checkGains 21 49686 1056 39 = true := by decide +kernel

private theorem partBoth1056k21_21_0 : entry policyBoth1056k21 21 21 254000 170353 2 1 = true := by decide +kernel

private theorem partBoth1056k21_21_1 : entry policyBoth1056k21 21 21 170353 124774 3 1 = true := by decide +kernel

private theorem partBoth1056k21_21_2 : entry policyBoth1056k21 21 21 124774 99589 4 1 = true := by decide +kernel

private theorem partBoth1056k21_21_3 : entry policyBoth1056k21 21 21 99589 78942 4 999 = true := by decide +kernel

private theorem partBoth1056k21_21_4 : entry policyBoth1056k21 21 21 78942 63990 5 999 = true := by decide +kernel

private theorem partBoth1056k21_21_5 : entry policyBoth1056k21 21 21 63990 55633 5 999 = true := by decide +kernel

private theorem partBoth1056k21_21_6 : entry policyBoth1056k21 21 21 55633 50408 5 999 = true := by decide +kernel

private theorem partBoth1056k21_21_7 : entry policyBoth1056k21 21 21 50408 47131 5 999 = true := by decide +kernel

private theorem partBoth1056k21_21_8 : entry policyBoth1056k21 21 21 47131 44985 5 999 = true := by decide +kernel

private theorem partBoth1056k21_21_9 : entry policyBoth1056k21 21 21 44985 43642 5 999 = true := by decide +kernel

private theorem partBoth1056k21_21_10 : entry policyBoth1056k21 21 21 43642 42859 5 999 = true := by decide +kernel

private theorem partBoth1056k21_21_11 : entry policyBoth1056k21 21 21 42859 42229 5 999 = true := by decide +kernel

private theorem partBoth1056k21_21_12 : entry policyBoth1056k21 21 21 42229 41126 5 0 = true := by decide +kernel

private theorem partBoth1056k21_21_13 : entry policyBoth1056k21 21 21 41126 39053 5 0 = true := by decide +kernel

private theorem partBoth1056k21_21_14 : entry policyBoth1056k21 21 21 39053 35179 5 0 = true := by decide +kernel

private theorem partBoth1056k21_21_15 : entry policyBoth1056k21 21 21 35179 29391 4 0 = true := by decide +kernel

private theorem partBoth1056k21_21_16 : entry policyBoth1056k21 21 21 29391 17421 4 0 = true := by decide +kernel

private theorem partBoth1056k21_21_17 : entry policyBoth1056k21 21 21 17421 0 3 0 = true := by decide +kernel

theorem cBoth1056k21_21 : Covers policyBoth1056k21 21 21 :=
  ChainAt.cons partBoth1056k21_21_0 (ChainAt.cons partBoth1056k21_21_1 (ChainAt.cons partBoth1056k21_21_2 (ChainAt.cons partBoth1056k21_21_3 (ChainAt.cons partBoth1056k21_21_4 (ChainAt.cons partBoth1056k21_21_5 (ChainAt.cons partBoth1056k21_21_6 (ChainAt.cons partBoth1056k21_21_7 (ChainAt.cons partBoth1056k21_21_8 (ChainAt.cons partBoth1056k21_21_9 (ChainAt.cons partBoth1056k21_21_10 (ChainAt.cons partBoth1056k21_21_11 (ChainAt.cons partBoth1056k21_21_12 (ChainAt.cons partBoth1056k21_21_13 (ChainAt.cons partBoth1056k21_21_14 (ChainAt.cons partBoth1056k21_21_15 (ChainAt.cons partBoth1056k21_21_16 (ChainAt.endAt partBoth1056k21_21_17)))))))))))))))))

theorem tableBoth1056k21 : Table policyBoth1056k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1056k21_21⟩

end Conjectures.Erdos272.ShortBound.HitCheck
