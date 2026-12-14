module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1079 with witness sizes from 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1000k18 : Mid.Policy := ⟨1000, 1079, 8, 5, 6506, 94672, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1000k18 : WorstPoint.checkGains 18 42631 1000 80 = true := by decide +kernel

private theorem partBoth1000k18_18_0 : entry policyBoth1000k18 18 18 254000 222328 1 1 = true := by decide +kernel

private theorem partBoth1000k18_18_1 : entry policyBoth1000k18 18 18 222328 135633 2 1 = true := by decide +kernel

private theorem partBoth1000k18_18_2 : entry policyBoth1000k18 18 18 135633 111200 3 1 = true := by decide +kernel

private theorem partBoth1000k18_18_3 : entry policyBoth1000k18 18 18 111200 93364 3 1 = true := by decide +kernel

private theorem partBoth1000k18_18_4 : entry policyBoth1000k18 18 18 93364 77500 3 999 = true := by decide +kernel

private theorem partBoth1000k18_18_5 : entry policyBoth1000k18 18 18 77500 62609 4 999 = true := by decide +kernel

private theorem partBoth1000k18_18_6 : entry policyBoth1000k18 18 18 62609 53888 4 999 = true := by decide +kernel

private theorem partBoth1000k18_18_7 : entry policyBoth1000k18 18 18 53888 48051 4 999 = true := by decide +kernel

private theorem partBoth1000k18_18_8 : entry policyBoth1000k18 18 18 48051 43985 4 999 = true := by decide +kernel

private theorem partBoth1000k18_18_9 : entry policyBoth1000k18 18 18 43985 41162 4 999 = true := by decide +kernel

private theorem partBoth1000k18_18_10 : entry policyBoth1000k18 18 18 41162 39007 4 999 = true := by decide +kernel

private theorem partBoth1000k18_18_11 : entry policyBoth1000k18 18 18 39007 36169 5 999 = true := by decide +kernel

private theorem partBoth1000k18_18_12 : entry policyBoth1000k18 18 18 36169 33731 5 999 = true := by decide +kernel

private theorem partBoth1000k18_18_13 : entry policyBoth1000k18 18 18 33731 31372 5 999 = true := by decide +kernel

private theorem partBoth1000k18_18_14 : entry policyBoth1000k18 18 18 31372 28933 5 999 = true := by decide +kernel

private theorem partBoth1000k18_18_15 : entry policyBoth1000k18 18 18 28933 26772 5 999 = true := by decide +kernel

private theorem partBoth1000k18_18_16 : entry policyBoth1000k18 18 18 26772 24270 5 999 = true := by decide +kernel

private theorem partBoth1000k18_18_17 : entry policyBoth1000k18 18 18 24270 20966 5 999 = true := by decide +kernel

private theorem partBoth1000k18_18_18 : entry policyBoth1000k18 18 18 20966 17211 5 999 = true := by decide +kernel

private theorem partBoth1000k18_18_19 : entry policyBoth1000k18 18 18 17211 10433 4 0 = true := by decide +kernel

private theorem partBoth1000k18_18_20 : entry policyBoth1000k18 18 18 10433 4740 2 0 = true := by decide +kernel

private theorem partBoth1000k18_18_21 : entry policyBoth1000k18 18 18 4740 0 2 0 = true := by decide +kernel

theorem cBoth1000k18_18 : Covers policyBoth1000k18 18 18 :=
  ChainAt.cons partBoth1000k18_18_0 (ChainAt.cons partBoth1000k18_18_1 (ChainAt.cons partBoth1000k18_18_2 (ChainAt.cons partBoth1000k18_18_3 (ChainAt.cons partBoth1000k18_18_4 (ChainAt.cons partBoth1000k18_18_5 (ChainAt.cons partBoth1000k18_18_6 (ChainAt.cons partBoth1000k18_18_7 (ChainAt.cons partBoth1000k18_18_8 (ChainAt.cons partBoth1000k18_18_9 (ChainAt.cons partBoth1000k18_18_10 (ChainAt.cons partBoth1000k18_18_11 (ChainAt.cons partBoth1000k18_18_12 (ChainAt.cons partBoth1000k18_18_13 (ChainAt.cons partBoth1000k18_18_14 (ChainAt.cons partBoth1000k18_18_15 (ChainAt.cons partBoth1000k18_18_16 (ChainAt.cons partBoth1000k18_18_17 (ChainAt.cons partBoth1000k18_18_18 (ChainAt.cons partBoth1000k18_18_19 (ChainAt.cons partBoth1000k18_18_20 (ChainAt.endAt partBoth1000k18_18_21)))))))))))))))))))))

theorem tableBoth1000k18 : Table policyBoth1000k18 18 18 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1000k18_18⟩

end Conjectures.Erdos272.ShortBound.HitCheck
