module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 603 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove7b11n575k26 : Mid.Policy := ⟨575, 603, 26, 12, 13722, 90804, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove7b11n575k26_26_0 : entry policyMangrove7b11n575k26 26 26 254000 128328 1 1 = true := by decide +kernel

private theorem partMangrove7b11n575k26_26_1 : entry policyMangrove7b11n575k26 26 26 128328 87690 2 1 = true := by decide +kernel

private theorem partMangrove7b11n575k26_26_2 : entry policyMangrove7b11n575k26 26 26 87690 69207 2 998 = true := by decide +kernel

private theorem partMangrove7b11n575k26_26_3 : entry policyMangrove7b11n575k26 26 26 69207 50859 3 998 = true := by decide +kernel

private theorem partMangrove7b11n575k26_26_4 : entry policyMangrove7b11n575k26 26 26 50859 40121 4 998 = true := by decide +kernel

private theorem partMangrove7b11n575k26_26_5 : entry policyMangrove7b11n575k26 26 26 40121 34437 4 998 = true := by decide +kernel

private theorem partMangrove7b11n575k26_26_6 : entry policyMangrove7b11n575k26 26 26 34437 30851 5 998 = true := by decide +kernel

private theorem partMangrove7b11n575k26_26_7 : entry policyMangrove7b11n575k26 26 26 30851 28471 5 998 = true := by decide +kernel

private theorem partMangrove7b11n575k26_26_8 : entry policyMangrove7b11n575k26 26 26 28471 26602 5 998 = true := by decide +kernel

private theorem partMangrove7b11n575k26_26_9 : entry policyMangrove7b11n575k26 26 26 26602 24884 5 998 = true := by decide +kernel

private theorem partMangrove7b11n575k26_26_10 : entry policyMangrove7b11n575k26 26 26 24884 24033 5 998 = true := by decide +kernel

private theorem partMangrove7b11n575k26_26_11 : entry policyMangrove7b11n575k26 26 26 24033 22819 5 998 = true := by decide +kernel

private theorem partMangrove7b11n575k26_26_12 : entry policyMangrove7b11n575k26 26 26 22819 21410 4 0 = true := by decide +kernel

private theorem partMangrove7b11n575k26_26_13 : entry policyMangrove7b11n575k26 26 26 21410 19391 4 0 = true := by decide +kernel

private theorem partMangrove7b11n575k26_26_14 : entry policyMangrove7b11n575k26 26 26 19391 16445 4 0 = true := by decide +kernel

private theorem partMangrove7b11n575k26_26_15 : entry policyMangrove7b11n575k26 26 26 16445 11153 4 0 = true := by decide +kernel

private theorem partMangrove7b11n575k26_26_16 : entry policyMangrove7b11n575k26 26 26 11153 2022 3 0 = true := by decide +kernel

private theorem partMangrove7b11n575k26_26_17 : entry policyMangrove7b11n575k26 26 26 2022 0 1 1 = true := by decide +kernel

theorem cMangrove7b11n575k26_26 : Covers policyMangrove7b11n575k26 26 26 :=
  ChainAt.cons partMangrove7b11n575k26_26_0 (ChainAt.cons partMangrove7b11n575k26_26_1 (ChainAt.cons partMangrove7b11n575k26_26_2 (ChainAt.cons partMangrove7b11n575k26_26_3 (ChainAt.cons partMangrove7b11n575k26_26_4 (ChainAt.cons partMangrove7b11n575k26_26_5 (ChainAt.cons partMangrove7b11n575k26_26_6 (ChainAt.cons partMangrove7b11n575k26_26_7 (ChainAt.cons partMangrove7b11n575k26_26_8 (ChainAt.cons partMangrove7b11n575k26_26_9 (ChainAt.cons partMangrove7b11n575k26_26_10 (ChainAt.cons partMangrove7b11n575k26_26_11 (ChainAt.cons partMangrove7b11n575k26_26_12 (ChainAt.cons partMangrove7b11n575k26_26_13 (ChainAt.cons partMangrove7b11n575k26_26_14 (ChainAt.cons partMangrove7b11n575k26_26_15 (ChainAt.cons partMangrove7b11n575k26_26_16 (ChainAt.endAt partMangrove7b11n575k26_26_17)))))))))))))))))

theorem tableMangrove7b11n575k26 : Table policyMangrove7b11n575k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove7b11n575k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
