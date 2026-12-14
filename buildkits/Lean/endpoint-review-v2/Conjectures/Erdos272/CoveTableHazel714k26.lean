module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 714 through 739 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyHazel714k26 : Mid.Policy := ⟨714, 739, 8, 5, 11057, 95000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partHazel714k26_26_0 : entry policyHazel714k26 26 26 254000 149713 2 1 = true := by decide +kernel

private theorem partHazel714k26_26_1 : entry policyHazel714k26 26 26 149713 116406 3 1 = true := by decide +kernel

private theorem partHazel714k26_26_2 : entry policyHazel714k26 26 26 116406 92748 4 1 = true := by decide +kernel

private theorem partHazel714k26_26_3 : entry policyHazel714k26 26 26 92748 76461 4 998 = true := by decide +kernel

private theorem partHazel714k26_26_4 : entry policyHazel714k26 26 26 76461 66597 5 998 = true := by decide +kernel

private theorem partHazel714k26_26_5 : entry policyHazel714k26 26 26 66597 62599 5 998 = true := by decide +kernel

private theorem partHazel714k26_26_6 : entry policyHazel714k26 26 26 62599 60656 5 998 = true := by decide +kernel

private theorem partHazel714k26_26_7 : entry policyHazel714k26 26 26 60656 58662 5 0 = true := by decide +kernel

private theorem partHazel714k26_26_8 : entry policyHazel714k26 26 26 58662 56444 5 0 = true := by decide +kernel

private theorem partHazel714k26_26_9 : entry policyHazel714k26 26 26 56444 53854 5 0 = true := by decide +kernel

private theorem partHazel714k26_26_10 : entry policyHazel714k26 26 26 53854 50933 5 0 = true := by decide +kernel

private theorem partHazel714k26_26_11 : entry policyHazel714k26 26 26 50933 47640 5 0 = true := by decide +kernel

private theorem partHazel714k26_26_12 : entry policyHazel714k26 26 26 47640 43474 5 0 = true := by decide +kernel

private theorem partHazel714k26_26_13 : entry policyHazel714k26 26 26 43474 38310 5 0 = true := by decide +kernel

private theorem partHazel714k26_26_14 : entry policyHazel714k26 26 26 38310 33160 4 0 = true := by decide +kernel

private theorem partHazel714k26_26_15 : entry policyHazel714k26 26 26 33160 25328 4 0 = true := by decide +kernel

private theorem partHazel714k26_26_16 : entry policyHazel714k26 26 26 25328 13898 4 0 = true := by decide +kernel

private theorem partHazel714k26_26_17 : entry policyHazel714k26 26 26 13898 0 3 0 = true := by decide +kernel

theorem cHazel714k26_26 : Covers policyHazel714k26 26 26 :=
  ChainAt.cons partHazel714k26_26_0 (ChainAt.cons partHazel714k26_26_1 (ChainAt.cons partHazel714k26_26_2 (ChainAt.cons partHazel714k26_26_3 (ChainAt.cons partHazel714k26_26_4 (ChainAt.cons partHazel714k26_26_5 (ChainAt.cons partHazel714k26_26_6 (ChainAt.cons partHazel714k26_26_7 (ChainAt.cons partHazel714k26_26_8 (ChainAt.cons partHazel714k26_26_9 (ChainAt.cons partHazel714k26_26_10 (ChainAt.cons partHazel714k26_26_11 (ChainAt.cons partHazel714k26_26_12 (ChainAt.cons partHazel714k26_26_13 (ChainAt.cons partHazel714k26_26_14 (ChainAt.cons partHazel714k26_26_15 (ChainAt.cons partHazel714k26_26_16 (ChainAt.endAt partHazel714k26_26_17)))))))))))))))))

theorem tableHazel714k26 : Table policyHazel714k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cHazel714k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
