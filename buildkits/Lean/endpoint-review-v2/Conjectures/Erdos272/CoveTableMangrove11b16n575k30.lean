module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 603 with witness sizes from 30 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove11b16n575k30 : Mid.Policy := ⟨575, 603, 30, 17, 14618, 96187, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove11b16n575k30_30_0 : entry policyMangrove11b16n575k30 30 30 254000 198243 2 1 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_1 : entry policyMangrove11b16n575k30 30 30 198243 160539 3 1 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_2 : entry policyMangrove11b16n575k30 30 30 160539 141149 4 1 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_3 : entry policyMangrove11b16n575k30 30 30 141149 135421 5 1 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_4 : entry policyMangrove11b16n575k30 30 30 135421 134236 5 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_5 : entry policyMangrove11b16n575k30 30 30 134236 129995 5 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_6 : entry policyMangrove11b16n575k30 30 30 129995 127323 5 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_7 : entry policyMangrove11b16n575k30 30 30 127323 125719 5 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_8 : entry policyMangrove11b16n575k30 30 30 125719 124778 5 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_9 : entry policyMangrove11b16n575k30 30 30 124778 116679 5 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_10 : entry policyMangrove11b16n575k30 30 30 116679 106947 5 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_11 : entry policyMangrove11b16n575k30 30 30 106947 94521 5 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_12 : entry policyMangrove11b16n575k30 30 30 94521 84212 5 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_13 : entry policyMangrove11b16n575k30 30 30 84212 75480 5 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_14 : entry policyMangrove11b16n575k30 30 30 75480 70052 4 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_15 : entry policyMangrove11b16n575k30 30 30 70052 63108 5 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_16 : entry policyMangrove11b16n575k30 30 30 63108 58220 4 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_17 : entry policyMangrove11b16n575k30 30 30 58220 53535 4 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_18 : entry policyMangrove11b16n575k30 30 30 53535 48499 4 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_19 : entry policyMangrove11b16n575k30 30 30 48499 43006 4 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_20 : entry policyMangrove11b16n575k30 30 30 43006 37590 4 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_21 : entry policyMangrove11b16n575k30 30 30 37590 31399 4 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_22 : entry policyMangrove11b16n575k30 30 30 31399 23158 4 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_23 : entry policyMangrove11b16n575k30 30 30 23158 13721 4 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_24 : entry policyMangrove11b16n575k30 30 30 13721 807 3 0 = true := by decide +kernel

private theorem partMangrove11b16n575k30_30_25 : entry policyMangrove11b16n575k30 30 30 807 0 1 1 = true := by decide +kernel

theorem cMangrove11b16n575k30_30 : Covers policyMangrove11b16n575k30 30 30 :=
  ChainAt.cons partMangrove11b16n575k30_30_0 (ChainAt.cons partMangrove11b16n575k30_30_1 (ChainAt.cons partMangrove11b16n575k30_30_2 (ChainAt.cons partMangrove11b16n575k30_30_3 (ChainAt.cons partMangrove11b16n575k30_30_4 (ChainAt.cons partMangrove11b16n575k30_30_5 (ChainAt.cons partMangrove11b16n575k30_30_6 (ChainAt.cons partMangrove11b16n575k30_30_7 (ChainAt.cons partMangrove11b16n575k30_30_8 (ChainAt.cons partMangrove11b16n575k30_30_9 (ChainAt.cons partMangrove11b16n575k30_30_10 (ChainAt.cons partMangrove11b16n575k30_30_11 (ChainAt.cons partMangrove11b16n575k30_30_12 (ChainAt.cons partMangrove11b16n575k30_30_13 (ChainAt.cons partMangrove11b16n575k30_30_14 (ChainAt.cons partMangrove11b16n575k30_30_15 (ChainAt.cons partMangrove11b16n575k30_30_16 (ChainAt.cons partMangrove11b16n575k30_30_17 (ChainAt.cons partMangrove11b16n575k30_30_18 (ChainAt.cons partMangrove11b16n575k30_30_19 (ChainAt.cons partMangrove11b16n575k30_30_20 (ChainAt.cons partMangrove11b16n575k30_30_21 (ChainAt.cons partMangrove11b16n575k30_30_22 (ChainAt.cons partMangrove11b16n575k30_30_23 (ChainAt.cons partMangrove11b16n575k30_30_24 (ChainAt.endAt partMangrove11b16n575k30_30_25)))))))))))))))))))))))))

theorem tableMangrove11b16n575k30 : Table policyMangrove11b16n575k30 30 30 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove11b16n575k30_30⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
