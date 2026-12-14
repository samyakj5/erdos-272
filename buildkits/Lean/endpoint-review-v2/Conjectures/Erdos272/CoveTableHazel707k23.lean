module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 707 through 739 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyHazel707k23 : Mid.Policy := ⟨707, 739, 8, 5, 10599, 95000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partHazel707k23_23_0 : entry policyHazel707k23 23 23 254000 176571 1 1 = true := by decide +kernel

private theorem partHazel707k23_23_1 : entry policyHazel707k23 23 23 176571 111741 2 1 = true := by decide +kernel

private theorem partHazel707k23_23_2 : entry policyHazel707k23 23 23 111741 80696 3 1 = true := by decide +kernel

private theorem partHazel707k23_23_3 : entry policyHazel707k23 23 23 80696 61953 3 998 = true := by decide +kernel

private theorem partHazel707k23_23_4 : entry policyHazel707k23 23 23 61953 47889 4 998 = true := by decide +kernel

private theorem partHazel707k23_23_5 : entry policyHazel707k23 23 23 47889 41569 4 998 = true := by decide +kernel

private theorem partHazel707k23_23_6 : entry policyHazel707k23 23 23 41569 36489 5 998 = true := by decide +kernel

private theorem partHazel707k23_23_7 : entry policyHazel707k23 23 23 36489 33252 5 998 = true := by decide +kernel

private theorem partHazel707k23_23_8 : entry policyHazel707k23 23 23 33252 30911 5 998 = true := by decide +kernel

private theorem partHazel707k23_23_9 : entry policyHazel707k23 23 23 30911 28611 5 998 = true := by decide +kernel

private theorem partHazel707k23_23_10 : entry policyHazel707k23 23 23 28611 27332 5 998 = true := by decide +kernel

private theorem partHazel707k23_23_11 : entry policyHazel707k23 23 23 27332 25402 4 0 = true := by decide +kernel

private theorem partHazel707k23_23_12 : entry policyHazel707k23 23 23 25402 22290 4 0 = true := by decide +kernel

private theorem partHazel707k23_23_13 : entry policyHazel707k23 23 23 22290 16308 4 0 = true := by decide +kernel

private theorem partHazel707k23_23_14 : entry policyHazel707k23 23 23 16308 7662 3 0 = true := by decide +kernel

private theorem partHazel707k23_23_15 : entry policyHazel707k23 23 23 7662 0 2 0 = true := by decide +kernel

theorem cHazel707k23_23 : Covers policyHazel707k23 23 23 :=
  ChainAt.cons partHazel707k23_23_0 (ChainAt.cons partHazel707k23_23_1 (ChainAt.cons partHazel707k23_23_2 (ChainAt.cons partHazel707k23_23_3 (ChainAt.cons partHazel707k23_23_4 (ChainAt.cons partHazel707k23_23_5 (ChainAt.cons partHazel707k23_23_6 (ChainAt.cons partHazel707k23_23_7 (ChainAt.cons partHazel707k23_23_8 (ChainAt.cons partHazel707k23_23_9 (ChainAt.cons partHazel707k23_23_10 (ChainAt.cons partHazel707k23_23_11 (ChainAt.cons partHazel707k23_23_12 (ChainAt.cons partHazel707k23_23_13 (ChainAt.cons partHazel707k23_23_14 (ChainAt.endAt partHazel707k23_23_15)))))))))))))))

theorem tableHazel707k23 : Table policyHazel707k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cHazel707k23_23⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
