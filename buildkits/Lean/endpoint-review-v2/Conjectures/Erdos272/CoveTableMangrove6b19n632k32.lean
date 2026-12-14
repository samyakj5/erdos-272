module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 32 to 32. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b19n632k32 : Mid.Policy := ⟨632, 689, 32, 20, 13988, 89887, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove6b19n632k32_32_0 : entry policyMangrove6b19n632k32 32 32 254000 189040 3 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_1 : entry policyMangrove6b19n632k32 32 32 189040 159714 5 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_2 : entry policyMangrove6b19n632k32 32 32 159714 143555 5 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_3 : entry policyMangrove6b19n632k32 32 32 143555 134494 5 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_4 : entry policyMangrove6b19n632k32 32 32 134494 129308 5 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_5 : entry policyMangrove6b19n632k32 32 32 129308 126333 5 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_6 : entry policyMangrove6b19n632k32 32 32 126333 124436 5 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_7 : entry policyMangrove6b19n632k32 32 32 124436 115786 5 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_8 : entry policyMangrove6b19n632k32 32 32 115786 106070 5 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_9 : entry policyMangrove6b19n632k32 32 32 106070 94122 5 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_10 : entry policyMangrove6b19n632k32 32 32 94122 84247 5 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_11 : entry policyMangrove6b19n632k32 32 32 84247 76233 5 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_12 : entry policyMangrove6b19n632k32 32 32 76233 69383 5 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_13 : entry policyMangrove6b19n632k32 32 32 69383 63432 5 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_14 : entry policyMangrove6b19n632k32 32 32 63432 58422 5 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_15 : entry policyMangrove6b19n632k32 32 32 58422 53800 5 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_16 : entry policyMangrove6b19n632k32 32 32 53800 49239 5 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_17 : entry policyMangrove6b19n632k32 32 32 49239 44752 5 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_18 : entry policyMangrove6b19n632k32 32 32 44752 41356 4 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_19 : entry policyMangrove6b19n632k32 32 32 41356 36578 5 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_20 : entry policyMangrove6b19n632k32 32 32 36578 32580 4 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_21 : entry policyMangrove6b19n632k32 32 32 32580 27693 4 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_22 : entry policyMangrove6b19n632k32 32 32 27693 21587 4 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_23 : entry policyMangrove6b19n632k32 32 32 21587 14525 4 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_24 : entry policyMangrove6b19n632k32 32 32 14525 5819 3 0 = true := by decide +kernel

private theorem partMangrove6b19n632k32_32_25 : entry policyMangrove6b19n632k32 32 32 5819 0 2 0 = true := by decide +kernel

theorem cMangrove6b19n632k32_32 : Covers policyMangrove6b19n632k32 32 32 :=
  ChainAt.cons partMangrove6b19n632k32_32_0 (ChainAt.cons partMangrove6b19n632k32_32_1 (ChainAt.cons partMangrove6b19n632k32_32_2 (ChainAt.cons partMangrove6b19n632k32_32_3 (ChainAt.cons partMangrove6b19n632k32_32_4 (ChainAt.cons partMangrove6b19n632k32_32_5 (ChainAt.cons partMangrove6b19n632k32_32_6 (ChainAt.cons partMangrove6b19n632k32_32_7 (ChainAt.cons partMangrove6b19n632k32_32_8 (ChainAt.cons partMangrove6b19n632k32_32_9 (ChainAt.cons partMangrove6b19n632k32_32_10 (ChainAt.cons partMangrove6b19n632k32_32_11 (ChainAt.cons partMangrove6b19n632k32_32_12 (ChainAt.cons partMangrove6b19n632k32_32_13 (ChainAt.cons partMangrove6b19n632k32_32_14 (ChainAt.cons partMangrove6b19n632k32_32_15 (ChainAt.cons partMangrove6b19n632k32_32_16 (ChainAt.cons partMangrove6b19n632k32_32_17 (ChainAt.cons partMangrove6b19n632k32_32_18 (ChainAt.cons partMangrove6b19n632k32_32_19 (ChainAt.cons partMangrove6b19n632k32_32_20 (ChainAt.cons partMangrove6b19n632k32_32_21 (ChainAt.cons partMangrove6b19n632k32_32_22 (ChainAt.cons partMangrove6b19n632k32_32_23 (ChainAt.cons partMangrove6b19n632k32_32_24 (ChainAt.endAt partMangrove6b19n632k32_32_25)))))))))))))))))))))))))

theorem tableMangrove6b19n632k32 : Table policyMangrove6b19n632k32 32 32 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b19n632k32_32⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
