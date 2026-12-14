module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 36 to 36. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b22n575k36 : Mid.Policy := ⟨575, 631, 36, 23, 16128, 87829, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove6b22n575k36_36_0 : entry policyMangrove6b22n575k36 36 36 254000 169674 3 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_1 : entry policyMangrove6b22n575k36 36 36 169674 142816 4 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_2 : entry policyMangrove6b22n575k36 36 36 142816 128588 4 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_3 : entry policyMangrove6b22n575k36 36 36 128588 116934 5 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_4 : entry policyMangrove6b22n575k36 36 36 116934 103647 4 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_5 : entry policyMangrove6b22n575k36 36 36 103647 91051 4 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_6 : entry policyMangrove6b22n575k36 36 36 91051 81611 4 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_7 : entry policyMangrove6b22n575k36 36 36 81611 74295 4 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_8 : entry policyMangrove6b22n575k36 36 36 74295 68407 4 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_9 : entry policyMangrove6b22n575k36 36 36 68407 61830 5 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_10 : entry policyMangrove6b22n575k36 36 36 61830 56428 5 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_11 : entry policyMangrove6b22n575k36 36 36 56428 51963 5 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_12 : entry policyMangrove6b22n575k36 36 36 51963 48054 5 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_13 : entry policyMangrove6b22n575k36 36 36 48054 45012 5 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_14 : entry policyMangrove6b22n575k36 36 36 45012 42097 5 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_15 : entry policyMangrove6b22n575k36 36 36 42097 39185 5 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_16 : entry policyMangrove6b22n575k36 36 36 39185 36703 4 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_17 : entry policyMangrove6b22n575k36 36 36 36703 33386 5 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_18 : entry policyMangrove6b22n575k36 36 36 33386 30539 5 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_19 : entry policyMangrove6b22n575k36 36 36 30539 28082 5 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_20 : entry policyMangrove6b22n575k36 36 36 28082 26449 4 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_21 : entry policyMangrove6b22n575k36 36 36 26449 24965 4 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_22 : entry policyMangrove6b22n575k36 36 36 24965 23458 4 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_23 : entry policyMangrove6b22n575k36 36 36 23458 21134 4 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_24 : entry policyMangrove6b22n575k36 36 36 21134 17893 4 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_25 : entry policyMangrove6b22n575k36 36 36 17893 13373 4 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_26 : entry policyMangrove6b22n575k36 36 36 13373 7984 4 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_27 : entry policyMangrove6b22n575k36 36 36 7984 2051 3 0 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_28 : entry policyMangrove6b22n575k36 36 36 2051 814 1 1 = true := by decide +kernel

private theorem partMangrove6b22n575k36_36_29 : entry policyMangrove6b22n575k36 36 36 814 0 1 1 = true := by decide +kernel

theorem cMangrove6b22n575k36_36 : Covers policyMangrove6b22n575k36 36 36 :=
  ChainAt.cons partMangrove6b22n575k36_36_0 (ChainAt.cons partMangrove6b22n575k36_36_1 (ChainAt.cons partMangrove6b22n575k36_36_2 (ChainAt.cons partMangrove6b22n575k36_36_3 (ChainAt.cons partMangrove6b22n575k36_36_4 (ChainAt.cons partMangrove6b22n575k36_36_5 (ChainAt.cons partMangrove6b22n575k36_36_6 (ChainAt.cons partMangrove6b22n575k36_36_7 (ChainAt.cons partMangrove6b22n575k36_36_8 (ChainAt.cons partMangrove6b22n575k36_36_9 (ChainAt.cons partMangrove6b22n575k36_36_10 (ChainAt.cons partMangrove6b22n575k36_36_11 (ChainAt.cons partMangrove6b22n575k36_36_12 (ChainAt.cons partMangrove6b22n575k36_36_13 (ChainAt.cons partMangrove6b22n575k36_36_14 (ChainAt.cons partMangrove6b22n575k36_36_15 (ChainAt.cons partMangrove6b22n575k36_36_16 (ChainAt.cons partMangrove6b22n575k36_36_17 (ChainAt.cons partMangrove6b22n575k36_36_18 (ChainAt.cons partMangrove6b22n575k36_36_19 (ChainAt.cons partMangrove6b22n575k36_36_20 (ChainAt.cons partMangrove6b22n575k36_36_21 (ChainAt.cons partMangrove6b22n575k36_36_22 (ChainAt.cons partMangrove6b22n575k36_36_23 (ChainAt.cons partMangrove6b22n575k36_36_24 (ChainAt.cons partMangrove6b22n575k36_36_25 (ChainAt.cons partMangrove6b22n575k36_36_26 (ChainAt.cons partMangrove6b22n575k36_36_27 (ChainAt.cons partMangrove6b22n575k36_36_28 (ChainAt.endAt partMangrove6b22n575k36_36_29)))))))))))))))))))))))))))))

theorem tableMangrove6b22n575k36 : Table policyMangrove6b22n575k36 36 36 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b22n575k36_36⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
