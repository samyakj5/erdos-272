module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 697 through 739 with witness sizes from 28 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyHazel697k28 : Mid.Policy := ⟨697, 739, 8, 5, 12172, 95000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partHazel697k28_28_0 : entry policyHazel697k28 28 28 254000 176151 2 1 = true := by decide +kernel

private theorem partHazel697k28_28_1 : entry policyHazel697k28 28 28 176151 137095 3 1 = true := by decide +kernel

private theorem partHazel697k28_28_2 : entry policyHazel697k28 28 28 137095 120306 4 1 = true := by decide +kernel

private theorem partHazel697k28_28_3 : entry policyHazel697k28 28 28 120306 109851 4 1 = true := by decide +kernel

private theorem partHazel697k28_28_4 : entry policyHazel697k28 28 28 109851 91910 5 998 = true := by decide +kernel

private theorem partHazel697k28_28_5 : entry policyHazel697k28 28 28 91910 85161 5 998 = true := by decide +kernel

private theorem partHazel697k28_28_6 : entry policyHazel697k28 28 28 85161 79218 5 0 = true := by decide +kernel

private theorem partHazel697k28_28_7 : entry policyHazel697k28 28 28 79218 73408 5 0 = true := by decide +kernel

private theorem partHazel697k28_28_8 : entry policyHazel697k28 28 28 73408 67686 5 0 = true := by decide +kernel

private theorem partHazel697k28_28_9 : entry policyHazel697k28 28 28 67686 62000 5 0 = true := by decide +kernel

private theorem partHazel697k28_28_10 : entry policyHazel697k28 28 28 62000 56204 5 0 = true := by decide +kernel

private theorem partHazel697k28_28_11 : entry policyHazel697k28 28 28 56204 50222 5 0 = true := by decide +kernel

private theorem partHazel697k28_28_12 : entry policyHazel697k28 28 28 50222 43620 5 0 = true := by decide +kernel

private theorem partHazel697k28_28_13 : entry policyHazel697k28 28 28 43620 37484 4 0 = true := by decide +kernel

private theorem partHazel697k28_28_14 : entry policyHazel697k28 28 28 37484 29713 4 0 = true := by decide +kernel

private theorem partHazel697k28_28_15 : entry policyHazel697k28 28 28 29713 18909 4 0 = true := by decide +kernel

private theorem partHazel697k28_28_16 : entry policyHazel697k28 28 28 18909 6766 3 0 = true := by decide +kernel

private theorem partHazel697k28_28_17 : entry policyHazel697k28 28 28 6766 0 2 0 = true := by decide +kernel

theorem cHazel697k28_28 : Covers policyHazel697k28 28 28 :=
  ChainAt.cons partHazel697k28_28_0 (ChainAt.cons partHazel697k28_28_1 (ChainAt.cons partHazel697k28_28_2 (ChainAt.cons partHazel697k28_28_3 (ChainAt.cons partHazel697k28_28_4 (ChainAt.cons partHazel697k28_28_5 (ChainAt.cons partHazel697k28_28_6 (ChainAt.cons partHazel697k28_28_7 (ChainAt.cons partHazel697k28_28_8 (ChainAt.cons partHazel697k28_28_9 (ChainAt.cons partHazel697k28_28_10 (ChainAt.cons partHazel697k28_28_11 (ChainAt.cons partHazel697k28_28_12 (ChainAt.cons partHazel697k28_28_13 (ChainAt.cons partHazel697k28_28_14 (ChainAt.cons partHazel697k28_28_15 (ChainAt.cons partHazel697k28_28_16 (ChainAt.endAt partHazel697k28_28_17)))))))))))))))))

private theorem partHazel697k28_29_0 : entry policyHazel697k28 29 29 254000 199484 2 1 = true := by decide +kernel

private theorem partHazel697k28_29_1 : entry policyHazel697k28 29 29 199484 155258 3 1 = true := by decide +kernel

private theorem partHazel697k28_29_2 : entry policyHazel697k28 29 29 155258 133078 4 1 = true := by decide +kernel

private theorem partHazel697k28_29_3 : entry policyHazel697k28 29 29 133078 124537 5 1 = true := by decide +kernel

private theorem partHazel697k28_29_4 : entry policyHazel697k28 29 29 124537 115919 5 1 = true := by decide +kernel

private theorem partHazel697k28_29_5 : entry policyHazel697k28 29 29 115919 108990 5 0 = true := by decide +kernel

private theorem partHazel697k28_29_6 : entry policyHazel697k28 29 29 108990 96880 5 0 = true := by decide +kernel

private theorem partHazel697k28_29_7 : entry policyHazel697k28 29 29 96880 85805 5 0 = true := by decide +kernel

private theorem partHazel697k28_29_8 : entry policyHazel697k28 29 29 85805 75751 5 0 = true := by decide +kernel

private theorem partHazel697k28_29_9 : entry policyHazel697k28 29 29 75751 66308 5 0 = true := by decide +kernel

private theorem partHazel697k28_29_10 : entry policyHazel697k28 29 29 66308 57133 5 0 = true := by decide +kernel

private theorem partHazel697k28_29_11 : entry policyHazel697k28 29 29 57133 47894 5 0 = true := by decide +kernel

private theorem partHazel697k28_29_12 : entry policyHazel697k28 29 29 47894 40254 4 0 = true := by decide +kernel

private theorem partHazel697k28_29_13 : entry policyHazel697k28 29 29 40254 31093 4 0 = true := by decide +kernel

private theorem partHazel697k28_29_14 : entry policyHazel697k28 29 29 31093 19222 4 0 = true := by decide +kernel

private theorem partHazel697k28_29_15 : entry policyHazel697k28 29 29 19222 6394 3 0 = true := by decide +kernel

private theorem partHazel697k28_29_16 : entry policyHazel697k28 29 29 6394 0 2 0 = true := by decide +kernel

theorem cHazel697k28_29 : Covers policyHazel697k28 29 29 :=
  ChainAt.cons partHazel697k28_29_0 (ChainAt.cons partHazel697k28_29_1 (ChainAt.cons partHazel697k28_29_2 (ChainAt.cons partHazel697k28_29_3 (ChainAt.cons partHazel697k28_29_4 (ChainAt.cons partHazel697k28_29_5 (ChainAt.cons partHazel697k28_29_6 (ChainAt.cons partHazel697k28_29_7 (ChainAt.cons partHazel697k28_29_8 (ChainAt.cons partHazel697k28_29_9 (ChainAt.cons partHazel697k28_29_10 (ChainAt.cons partHazel697k28_29_11 (ChainAt.cons partHazel697k28_29_12 (ChainAt.cons partHazel697k28_29_13 (ChainAt.cons partHazel697k28_29_14 (ChainAt.cons partHazel697k28_29_15 (ChainAt.endAt partHazel697k28_29_16))))))))))))))))

private theorem partHazel697k28_30_0 : entry policyHazel697k28 30 30 254000 199374 2 1 = true := by decide +kernel

private theorem partHazel697k28_30_1 : entry policyHazel697k28 30 30 199374 155105 3 1 = true := by decide +kernel

private theorem partHazel697k28_30_2 : entry policyHazel697k28 30 30 155105 132569 4 1 = true := by decide +kernel

private theorem partHazel697k28_30_3 : entry policyHazel697k28 30 30 132569 124018 5 1 = true := by decide +kernel

private theorem partHazel697k28_30_4 : entry policyHazel697k28 30 30 124018 113979 5 0 = true := by decide +kernel

private theorem partHazel697k28_30_5 : entry policyHazel697k28 30 30 113979 102163 5 0 = true := by decide +kernel

private theorem partHazel697k28_30_6 : entry policyHazel697k28 30 30 102163 86608 5 0 = true := by decide +kernel

private theorem partHazel697k28_30_7 : entry policyHazel697k28 30 30 86608 73053 5 0 = true := by decide +kernel

private theorem partHazel697k28_30_8 : entry policyHazel697k28 30 30 73053 60834 5 0 = true := by decide +kernel

private theorem partHazel697k28_30_9 : entry policyHazel697k28 30 30 60834 51919 4 0 = true := by decide +kernel

private theorem partHazel697k28_30_10 : entry policyHazel697k28 30 30 51919 42367 4 0 = true := by decide +kernel

private theorem partHazel697k28_30_11 : entry policyHazel697k28 30 30 42367 31736 4 0 = true := by decide +kernel

private theorem partHazel697k28_30_12 : entry policyHazel697k28 30 30 31736 18729 4 0 = true := by decide +kernel

private theorem partHazel697k28_30_13 : entry policyHazel697k28 30 30 18729 4836 3 0 = true := by decide +kernel

private theorem partHazel697k28_30_14 : entry policyHazel697k28 30 30 4836 1437 1 1 = true := by decide +kernel

private theorem partHazel697k28_30_15 : entry policyHazel697k28 30 30 1437 0 1 1 = true := by decide +kernel

theorem cHazel697k28_30 : Covers policyHazel697k28 30 30 :=
  ChainAt.cons partHazel697k28_30_0 (ChainAt.cons partHazel697k28_30_1 (ChainAt.cons partHazel697k28_30_2 (ChainAt.cons partHazel697k28_30_3 (ChainAt.cons partHazel697k28_30_4 (ChainAt.cons partHazel697k28_30_5 (ChainAt.cons partHazel697k28_30_6 (ChainAt.cons partHazel697k28_30_7 (ChainAt.cons partHazel697k28_30_8 (ChainAt.cons partHazel697k28_30_9 (ChainAt.cons partHazel697k28_30_10 (ChainAt.cons partHazel697k28_30_11 (ChainAt.cons partHazel697k28_30_12 (ChainAt.cons partHazel697k28_30_13 (ChainAt.cons partHazel697k28_30_14 (ChainAt.endAt partHazel697k28_30_15)))))))))))))))

theorem tableHazel697k28 : Table policyHazel697k28 28 30 := by
  intro h hh hm
  by_cases h28 : h ≤ 28
  · exact ⟨_,_,by omega,h28,cHazel697k28_28⟩
  by_cases h29 : h ≤ 29
  · exact ⟨_,_,by omega,h29,cHazel697k28_29⟩
  exact ⟨_,_,by omega,by omega,cHazel697k28_30⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
