module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1056 through 1099 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1056k22 : Mid.Policy := ⟨1056, 1099, 8, 5, 6910, 96582, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1056k22 : WorstPoint.checkGains 22 51721 1056 44 = true := by decide +kernel

private theorem partBoth1056k22_22_0 : entry policyBoth1056k22 22 22 254000 187648 2 1 = true := by decide +kernel

private theorem partBoth1056k22_22_1 : entry policyBoth1056k22 22 22 187648 138491 3 1 = true := by decide +kernel

private theorem partBoth1056k22_22_2 : entry policyBoth1056k22 22 22 138491 114430 4 1 = true := by decide +kernel

private theorem partBoth1056k22_22_3 : entry policyBoth1056k22 22 22 114430 98129 4 1 = true := by decide +kernel

private theorem partBoth1056k22_22_4 : entry policyBoth1056k22 22 22 98129 77506 5 999 = true := by decide +kernel

private theorem partBoth1056k22_22_5 : entry policyBoth1056k22 22 22 77506 67544 5 999 = true := by decide +kernel

private theorem partBoth1056k22_22_6 : entry policyBoth1056k22 22 22 67544 62272 5 999 = true := by decide +kernel

private theorem partBoth1056k22_22_7 : entry policyBoth1056k22 22 22 62272 58235 6 999 = true := by decide +kernel

private theorem partBoth1056k22_22_8 : entry policyBoth1056k22 22 22 58235 55607 6 999 = true := by decide +kernel

private theorem partBoth1056k22_22_9 : entry policyBoth1056k22 22 22 55607 53662 6 999 = true := by decide +kernel

private theorem partBoth1056k22_22_10 : entry policyBoth1056k22 22 22 53662 51730 5 0 = true := by decide +kernel

private theorem partBoth1056k22_22_11 : entry policyBoth1056k22 22 22 51730 48552 5 0 = true := by decide +kernel

private theorem partBoth1056k22_22_12 : entry policyBoth1056k22 22 22 48552 43256 5 0 = true := by decide +kernel

private theorem partBoth1056k22_22_13 : entry policyBoth1056k22 22 22 43256 34184 5 0 = true := by decide +kernel

private theorem partBoth1056k22_22_14 : entry policyBoth1056k22 22 22 34184 19755 4 0 = true := by decide +kernel

private theorem partBoth1056k22_22_15 : entry policyBoth1056k22 22 22 19755 0 3 0 = true := by decide +kernel

theorem cBoth1056k22_22 : Covers policyBoth1056k22 22 22 :=
  ChainAt.cons partBoth1056k22_22_0 (ChainAt.cons partBoth1056k22_22_1 (ChainAt.cons partBoth1056k22_22_2 (ChainAt.cons partBoth1056k22_22_3 (ChainAt.cons partBoth1056k22_22_4 (ChainAt.cons partBoth1056k22_22_5 (ChainAt.cons partBoth1056k22_22_6 (ChainAt.cons partBoth1056k22_22_7 (ChainAt.cons partBoth1056k22_22_8 (ChainAt.cons partBoth1056k22_22_9 (ChainAt.cons partBoth1056k22_22_10 (ChainAt.cons partBoth1056k22_22_11 (ChainAt.cons partBoth1056k22_22_12 (ChainAt.cons partBoth1056k22_22_13 (ChainAt.cons partBoth1056k22_22_14 (ChainAt.endAt partBoth1056k22_22_15)))))))))))))))

theorem tableBoth1056k22 : Table policyBoth1056k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1056k22_22⟩

end Conjectures.Erdos272.ShortBound.HitCheck
