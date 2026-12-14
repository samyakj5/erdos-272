module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 696 with witness sizes from 28 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyHazel690k28 : Mid.Policy := ⟨690, 696, 8, 5, 12072, 95000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partHazel690k28_28_0 : entry policyHazel690k28 28 28 254000 178442 2 1 = true := by decide +kernel

private theorem partHazel690k28_28_1 : entry policyHazel690k28 28 28 178442 139699 3 1 = true := by decide +kernel

private theorem partHazel690k28_28_2 : entry policyHazel690k28 28 28 139699 123076 4 1 = true := by decide +kernel

private theorem partHazel690k28_28_3 : entry policyHazel690k28 28 28 123076 109570 5 1 = true := by decide +kernel

private theorem partHazel690k28_28_4 : entry policyHazel690k28 28 28 109570 90510 5 998 = true := by decide +kernel

private theorem partHazel690k28_28_5 : entry policyHazel690k28 28 28 90510 79658 5 0 = true := by decide +kernel

private theorem partHazel690k28_28_6 : entry policyHazel690k28 28 28 79658 69504 5 0 = true := by decide +kernel

private theorem partHazel690k28_28_7 : entry policyHazel690k28 28 28 69504 59766 5 0 = true := by decide +kernel

private theorem partHazel690k28_28_8 : entry policyHazel690k28 28 28 59766 52724 4 0 = true := by decide +kernel

private theorem partHazel690k28_28_9 : entry policyHazel690k28 28 28 52724 45296 4 0 = true := by decide +kernel

private theorem partHazel690k28_28_10 : entry policyHazel690k28 28 28 45296 36652 4 0 = true := by decide +kernel

private theorem partHazel690k28_28_11 : entry policyHazel690k28 28 28 36652 25804 4 0 = true := by decide +kernel

private theorem partHazel690k28_28_12 : entry policyHazel690k28 28 28 25804 15500 3 0 = true := by decide +kernel

private theorem partHazel690k28_28_13 : entry policyHazel690k28 28 28 15500 0 3 0 = true := by decide +kernel

theorem cHazel690k28_28 : Covers policyHazel690k28 28 28 :=
  ChainAt.cons partHazel690k28_28_0 (ChainAt.cons partHazel690k28_28_1 (ChainAt.cons partHazel690k28_28_2 (ChainAt.cons partHazel690k28_28_3 (ChainAt.cons partHazel690k28_28_4 (ChainAt.cons partHazel690k28_28_5 (ChainAt.cons partHazel690k28_28_6 (ChainAt.cons partHazel690k28_28_7 (ChainAt.cons partHazel690k28_28_8 (ChainAt.cons partHazel690k28_28_9 (ChainAt.cons partHazel690k28_28_10 (ChainAt.cons partHazel690k28_28_11 (ChainAt.cons partHazel690k28_28_12 (ChainAt.endAt partHazel690k28_28_13)))))))))))))

private theorem partHazel690k28_29_0 : entry policyHazel690k28 29 30 254000 203477 2 1 = true := by decide +kernel

private theorem partHazel690k28_29_1 : entry policyHazel690k28 29 30 203477 155369 3 1 = true := by decide +kernel

private theorem partHazel690k28_29_2 : entry policyHazel690k28 29 30 155369 132410 4 1 = true := by decide +kernel

private theorem partHazel690k28_29_3 : entry policyHazel690k28 29 30 132410 123445 5 1 = true := by decide +kernel

private theorem partHazel690k28_29_4 : entry policyHazel690k28 29 30 123445 113605 5 0 = true := by decide +kernel

private theorem partHazel690k28_29_5 : entry policyHazel690k28 29 30 113605 102233 5 0 = true := by decide +kernel

private theorem partHazel690k28_29_6 : entry policyHazel690k28 29 30 102233 87374 5 0 = true := by decide +kernel

private theorem partHazel690k28_29_7 : entry policyHazel690k28 29 30 87374 74222 5 0 = true := by decide +kernel

private theorem partHazel690k28_29_8 : entry policyHazel690k28 29 30 74222 62404 5 0 = true := by decide +kernel

private theorem partHazel690k28_29_9 : entry policyHazel690k28 29 30 62404 54064 4 0 = true := by decide +kernel

private theorem partHazel690k28_29_10 : entry policyHazel690k28 29 30 54064 45167 4 0 = true := by decide +kernel

private theorem partHazel690k28_29_11 : entry policyHazel690k28 29 30 45167 35852 4 0 = true := by decide +kernel

private theorem partHazel690k28_29_12 : entry policyHazel690k28 29 30 35852 24652 4 0 = true := by decide +kernel

private theorem partHazel690k28_29_13 : entry policyHazel690k28 29 30 24652 14150 3 0 = true := by decide +kernel

private theorem partHazel690k28_29_14 : entry policyHazel690k28 29 30 14150 6006 2 0 = true := by decide +kernel

private theorem partHazel690k28_29_15 : entry policyHazel690k28 29 30 6006 0 2 0 = true := by decide +kernel

theorem cHazel690k28_29 : Covers policyHazel690k28 29 30 :=
  ChainAt.cons partHazel690k28_29_0 (ChainAt.cons partHazel690k28_29_1 (ChainAt.cons partHazel690k28_29_2 (ChainAt.cons partHazel690k28_29_3 (ChainAt.cons partHazel690k28_29_4 (ChainAt.cons partHazel690k28_29_5 (ChainAt.cons partHazel690k28_29_6 (ChainAt.cons partHazel690k28_29_7 (ChainAt.cons partHazel690k28_29_8 (ChainAt.cons partHazel690k28_29_9 (ChainAt.cons partHazel690k28_29_10 (ChainAt.cons partHazel690k28_29_11 (ChainAt.cons partHazel690k28_29_12 (ChainAt.cons partHazel690k28_29_13 (ChainAt.cons partHazel690k28_29_14 (ChainAt.endAt partHazel690k28_29_15)))))))))))))))

theorem tableHazel690k28 : Table policyHazel690k28 28 30 := by
  intro h hh hm
  by_cases h28 : h ≤ 28
  · exact ⟨_,_,by omega,h28,cHazel690k28_28⟩
  exact ⟨_,_,by omega,by omega,cHazel690k28_29⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
