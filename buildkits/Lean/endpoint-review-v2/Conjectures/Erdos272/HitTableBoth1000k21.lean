module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1001 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1000k21 : Mid.Policy := ⟨1000, 1001, 8, 5, 7077, 97124, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1000k21 : WorstPoint.checkGains 21 49741 1000 2 = true := by decide +kernel

private theorem partBoth1000k21_21_0 : entry policyBoth1000k21 21 21 254000 180875 2 1 = true := by decide +kernel

private theorem partBoth1000k21_21_1 : entry policyBoth1000k21 21 21 180875 130612 3 1 = true := by decide +kernel

private theorem partBoth1000k21_21_2 : entry policyBoth1000k21 21 21 130612 110779 4 1 = true := by decide +kernel

private theorem partBoth1000k21_21_3 : entry policyBoth1000k21 21 21 110779 93887 4 1 = true := by decide +kernel

private theorem partBoth1000k21_21_4 : entry policyBoth1000k21 21 21 93887 74536 5 999 = true := by decide +kernel

private theorem partBoth1000k21_21_5 : entry policyBoth1000k21 21 21 74536 64784 5 999 = true := by decide +kernel

private theorem partBoth1000k21_21_6 : entry policyBoth1000k21 21 21 64784 59085 5 999 = true := by decide +kernel

private theorem partBoth1000k21_21_7 : entry policyBoth1000k21 21 21 59085 55835 5 999 = true := by decide +kernel

private theorem partBoth1000k21_21_8 : entry policyBoth1000k21 21 21 55835 53757 5 999 = true := by decide +kernel

private theorem partBoth1000k21_21_9 : entry policyBoth1000k21 21 21 53757 52623 5 999 = true := by decide +kernel

private theorem partBoth1000k21_21_10 : entry policyBoth1000k21 21 21 52623 51913 5 999 = true := by decide +kernel

private theorem partBoth1000k21_21_11 : entry policyBoth1000k21 21 21 51913 51375 5 999 = true := by decide +kernel

private theorem partBoth1000k21_21_12 : entry policyBoth1000k21 21 21 51375 51044 5 999 = true := by decide +kernel

private theorem partBoth1000k21_21_13 : entry policyBoth1000k21 21 21 51044 50838 5 0 = true := by decide +kernel

private theorem partBoth1000k21_21_14 : entry policyBoth1000k21 21 21 50838 50407 5 0 = true := by decide +kernel

private theorem partBoth1000k21_21_15 : entry policyBoth1000k21 21 21 50407 49689 5 0 = true := by decide +kernel

private theorem partBoth1000k21_21_16 : entry policyBoth1000k21 21 21 49689 48491 5 0 = true := by decide +kernel

private theorem partBoth1000k21_21_17 : entry policyBoth1000k21 21 21 48491 46502 5 0 = true := by decide +kernel

private theorem partBoth1000k21_21_18 : entry policyBoth1000k21 21 21 46502 42968 5 0 = true := by decide +kernel

private theorem partBoth1000k21_21_19 : entry policyBoth1000k21 21 21 42968 36812 5 0 = true := by decide +kernel

private theorem partBoth1000k21_21_20 : entry policyBoth1000k21 21 21 36812 27025 4 0 = true := by decide +kernel

private theorem partBoth1000k21_21_21 : entry policyBoth1000k21 21 21 27025 6889 4 0 = true := by decide +kernel

private theorem partBoth1000k21_21_22 : entry policyBoth1000k21 21 21 6889 0 2 0 = true := by decide +kernel

theorem cBoth1000k21_21 : Covers policyBoth1000k21 21 21 :=
  ChainAt.cons partBoth1000k21_21_0 (ChainAt.cons partBoth1000k21_21_1 (ChainAt.cons partBoth1000k21_21_2 (ChainAt.cons partBoth1000k21_21_3 (ChainAt.cons partBoth1000k21_21_4 (ChainAt.cons partBoth1000k21_21_5 (ChainAt.cons partBoth1000k21_21_6 (ChainAt.cons partBoth1000k21_21_7 (ChainAt.cons partBoth1000k21_21_8 (ChainAt.cons partBoth1000k21_21_9 (ChainAt.cons partBoth1000k21_21_10 (ChainAt.cons partBoth1000k21_21_11 (ChainAt.cons partBoth1000k21_21_12 (ChainAt.cons partBoth1000k21_21_13 (ChainAt.cons partBoth1000k21_21_14 (ChainAt.cons partBoth1000k21_21_15 (ChainAt.cons partBoth1000k21_21_16 (ChainAt.cons partBoth1000k21_21_17 (ChainAt.cons partBoth1000k21_21_18 (ChainAt.cons partBoth1000k21_21_19 (ChainAt.cons partBoth1000k21_21_20 (ChainAt.cons partBoth1000k21_21_21 (ChainAt.endAt partBoth1000k21_21_22))))))))))))))))))))))

theorem tableBoth1000k21 : Table policyBoth1000k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1000k21_21⟩

end Conjectures.Erdos272.ShortBound.HitCheck
