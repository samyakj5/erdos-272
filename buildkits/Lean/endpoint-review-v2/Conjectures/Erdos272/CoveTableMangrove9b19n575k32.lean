module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 32 to 32. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove9b19n575k32 : Mid.Policy := ⟨575, 631, 32, 20, 15396, 93999, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove9b19n575k32_32_0 : entry policyMangrove9b19n575k32 32 32 254000 185747 3 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_1 : entry policyMangrove9b19n575k32 32 32 185747 158915 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_2 : entry policyMangrove9b19n575k32 32 32 158915 143082 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_3 : entry policyMangrove9b19n575k32 32 32 143082 134427 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_4 : entry policyMangrove9b19n575k32 32 32 134427 129502 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_5 : entry policyMangrove9b19n575k32 32 32 129502 126762 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_6 : entry policyMangrove9b19n575k32 32 32 126762 124871 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_7 : entry policyMangrove9b19n575k32 32 32 124871 116444 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_8 : entry policyMangrove9b19n575k32 32 32 116444 106808 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_9 : entry policyMangrove9b19n575k32 32 32 106808 95082 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_10 : entry policyMangrove9b19n575k32 32 32 95082 85670 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_11 : entry policyMangrove9b19n575k32 32 32 85670 77991 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_12 : entry policyMangrove9b19n575k32 32 32 77991 71862 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_13 : entry policyMangrove9b19n575k32 32 32 71862 66494 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_14 : entry policyMangrove9b19n575k32 32 32 66494 61722 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_15 : entry policyMangrove9b19n575k32 32 32 61722 57337 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_16 : entry policyMangrove9b19n575k32 32 32 57337 53576 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_17 : entry policyMangrove9b19n575k32 32 32 53576 49792 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_18 : entry policyMangrove9b19n575k32 32 32 49792 46883 4 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_19 : entry policyMangrove9b19n575k32 32 32 46883 42891 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_20 : entry policyMangrove9b19n575k32 32 32 42891 39330 5 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_21 : entry policyMangrove9b19n575k32 32 32 39330 36164 4 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_22 : entry policyMangrove9b19n575k32 32 32 36164 32238 4 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_23 : entry policyMangrove9b19n575k32 32 32 32238 27370 4 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_24 : entry policyMangrove9b19n575k32 32 32 27370 22102 4 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_25 : entry policyMangrove9b19n575k32 32 32 22102 16173 4 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_26 : entry policyMangrove9b19n575k32 32 32 16173 8775 3 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_27 : entry policyMangrove9b19n575k32 32 32 8775 2484 2 0 = true := by decide +kernel

private theorem partMangrove9b19n575k32_32_28 : entry policyMangrove9b19n575k32 32 32 2484 0 1 1 = true := by decide +kernel

theorem cMangrove9b19n575k32_32 : Covers policyMangrove9b19n575k32 32 32 :=
  ChainAt.cons partMangrove9b19n575k32_32_0 (ChainAt.cons partMangrove9b19n575k32_32_1 (ChainAt.cons partMangrove9b19n575k32_32_2 (ChainAt.cons partMangrove9b19n575k32_32_3 (ChainAt.cons partMangrove9b19n575k32_32_4 (ChainAt.cons partMangrove9b19n575k32_32_5 (ChainAt.cons partMangrove9b19n575k32_32_6 (ChainAt.cons partMangrove9b19n575k32_32_7 (ChainAt.cons partMangrove9b19n575k32_32_8 (ChainAt.cons partMangrove9b19n575k32_32_9 (ChainAt.cons partMangrove9b19n575k32_32_10 (ChainAt.cons partMangrove9b19n575k32_32_11 (ChainAt.cons partMangrove9b19n575k32_32_12 (ChainAt.cons partMangrove9b19n575k32_32_13 (ChainAt.cons partMangrove9b19n575k32_32_14 (ChainAt.cons partMangrove9b19n575k32_32_15 (ChainAt.cons partMangrove9b19n575k32_32_16 (ChainAt.cons partMangrove9b19n575k32_32_17 (ChainAt.cons partMangrove9b19n575k32_32_18 (ChainAt.cons partMangrove9b19n575k32_32_19 (ChainAt.cons partMangrove9b19n575k32_32_20 (ChainAt.cons partMangrove9b19n575k32_32_21 (ChainAt.cons partMangrove9b19n575k32_32_22 (ChainAt.cons partMangrove9b19n575k32_32_23 (ChainAt.cons partMangrove9b19n575k32_32_24 (ChainAt.cons partMangrove9b19n575k32_32_25 (ChainAt.cons partMangrove9b19n575k32_32_26 (ChainAt.cons partMangrove9b19n575k32_32_27 (ChainAt.endAt partMangrove9b19n575k32_32_28))))))))))))))))))))))))))))

theorem tableMangrove9b19n575k32 : Table policyMangrove9b19n575k32 32 32 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove9b19n575k32_32⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
