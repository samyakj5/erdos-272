module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 718 through 739 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyHazel718k25 : Mid.Policy := ⟨718, 739, 8, 5, 10890, 95000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partHazel718k25_25_0 : entry policyHazel718k25 25 25 254000 212800 1 1 = true := by decide +kernel

private theorem partHazel718k25_25_1 : entry policyHazel718k25 25 25 212800 127653 2 1 = true := by decide +kernel

private theorem partHazel718k25_25_2 : entry policyHazel718k25 25 25 127653 101276 3 1 = true := by decide +kernel

private theorem partHazel718k25_25_3 : entry policyHazel718k25 25 25 101276 77920 3 998 = true := by decide +kernel

private theorem partHazel718k25_25_4 : entry policyHazel718k25 25 25 77920 60153 4 998 = true := by decide +kernel

private theorem partHazel718k25_25_5 : entry policyHazel718k25 25 25 60153 50257 5 998 = true := by decide +kernel

private theorem partHazel718k25_25_6 : entry policyHazel718k25 25 25 50257 45458 5 998 = true := by decide +kernel

private theorem partHazel718k25_25_7 : entry policyHazel718k25 25 25 45458 43302 5 998 = true := by decide +kernel

private theorem partHazel718k25_25_8 : entry policyHazel718k25 25 25 43302 41164 5 0 = true := by decide +kernel

private theorem partHazel718k25_25_9 : entry policyHazel718k25 25 25 41164 38091 5 0 = true := by decide +kernel

private theorem partHazel718k25_25_10 : entry policyHazel718k25 25 25 38091 34169 5 0 = true := by decide +kernel

private theorem partHazel718k25_25_11 : entry policyHazel718k25 25 25 34169 29348 4 0 = true := by decide +kernel

private theorem partHazel718k25_25_12 : entry policyHazel718k25 25 25 29348 21995 4 0 = true := by decide +kernel

private theorem partHazel718k25_25_13 : entry policyHazel718k25 25 25 21995 13961 3 0 = true := by decide +kernel

private theorem partHazel718k25_25_14 : entry policyHazel718k25 25 25 13961 0 3 0 = true := by decide +kernel

theorem cHazel718k25_25 : Covers policyHazel718k25 25 25 :=
  ChainAt.cons partHazel718k25_25_0 (ChainAt.cons partHazel718k25_25_1 (ChainAt.cons partHazel718k25_25_2 (ChainAt.cons partHazel718k25_25_3 (ChainAt.cons partHazel718k25_25_4 (ChainAt.cons partHazel718k25_25_5 (ChainAt.cons partHazel718k25_25_6 (ChainAt.cons partHazel718k25_25_7 (ChainAt.cons partHazel718k25_25_8 (ChainAt.cons partHazel718k25_25_9 (ChainAt.cons partHazel718k25_25_10 (ChainAt.cons partHazel718k25_25_11 (ChainAt.cons partHazel718k25_25_12 (ChainAt.cons partHazel718k25_25_13 (ChainAt.endAt partHazel718k25_25_14))))))))))))))

theorem tableHazel718k25 : Table policyHazel718k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cHazel718k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
