module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 739 with witness sizes from 32 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyLemon690k32 : Mid.Policy := ⟨690, 739, 2, 1, 13728, 88000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partLemon690k32_32_0 : entry policyLemon690k32 32 34 254000 166569 2 1 = true := by decide +kernel

private theorem partLemon690k32_32_1 : entry policyLemon690k32 32 34 166569 131384 3 1 = true := by decide +kernel

private theorem partLemon690k32_32_2 : entry policyLemon690k32 32 34 131384 116053 4 1 = true := by decide +kernel

private theorem partLemon690k32_32_3 : entry policyLemon690k32 32 34 116053 98716 5 1 = true := by decide +kernel

private theorem partLemon690k32_32_4 : entry policyLemon690k32 32 34 98716 87794 5 998 = true := by decide +kernel

private theorem partLemon690k32_32_5 : entry policyLemon690k32 32 34 87794 80131 5 0 = true := by decide +kernel

private theorem partLemon690k32_32_6 : entry policyLemon690k32 32 34 80131 73806 5 0 = true := by decide +kernel

private theorem partLemon690k32_32_7 : entry policyLemon690k32 32 34 73806 68414 5 0 = true := by decide +kernel

private theorem partLemon690k32_32_8 : entry policyLemon690k32 32 34 68414 63820 5 0 = true := by decide +kernel

private theorem partLemon690k32_32_9 : entry policyLemon690k32 32 34 63820 59591 5 0 = true := by decide +kernel

private theorem partLemon690k32_32_10 : entry policyLemon690k32 32 34 59591 55929 5 0 = true := by decide +kernel

private theorem partLemon690k32_32_11 : entry policyLemon690k32 32 34 55929 52311 5 0 = true := by decide +kernel

private theorem partLemon690k32_32_12 : entry policyLemon690k32 32 34 52311 48754 5 0 = true := by decide +kernel

private theorem partLemon690k32_32_13 : entry policyLemon690k32 32 34 48754 45441 5 0 = true := by decide +kernel

private theorem partLemon690k32_32_14 : entry policyLemon690k32 32 34 45441 41959 5 0 = true := by decide +kernel

private theorem partLemon690k32_32_15 : entry policyLemon690k32 32 34 41959 38264 5 0 = true := by decide +kernel

private theorem partLemon690k32_32_16 : entry policyLemon690k32 32 34 38264 34305 5 0 = true := by decide +kernel

private theorem partLemon690k32_32_17 : entry policyLemon690k32 32 34 34305 29969 5 0 = true := by decide +kernel

private theorem partLemon690k32_32_18 : entry policyLemon690k32 32 34 29969 25246 4 0 = true := by decide +kernel

private theorem partLemon690k32_32_19 : entry policyLemon690k32 32 34 25246 19861 4 0 = true := by decide +kernel

private theorem partLemon690k32_32_20 : entry policyLemon690k32 32 34 19861 13380 4 0 = true := by decide +kernel

private theorem partLemon690k32_32_21 : entry policyLemon690k32 32 34 13380 5345 3 0 = true := by decide +kernel

private theorem partLemon690k32_32_22 : entry policyLemon690k32 32 34 5345 0 2 0 = true := by decide +kernel

theorem cLemon690k32_32 : Covers policyLemon690k32 32 34 :=
  ChainAt.cons partLemon690k32_32_0 (ChainAt.cons partLemon690k32_32_1 (ChainAt.cons partLemon690k32_32_2 (ChainAt.cons partLemon690k32_32_3 (ChainAt.cons partLemon690k32_32_4 (ChainAt.cons partLemon690k32_32_5 (ChainAt.cons partLemon690k32_32_6 (ChainAt.cons partLemon690k32_32_7 (ChainAt.cons partLemon690k32_32_8 (ChainAt.cons partLemon690k32_32_9 (ChainAt.cons partLemon690k32_32_10 (ChainAt.cons partLemon690k32_32_11 (ChainAt.cons partLemon690k32_32_12 (ChainAt.cons partLemon690k32_32_13 (ChainAt.cons partLemon690k32_32_14 (ChainAt.cons partLemon690k32_32_15 (ChainAt.cons partLemon690k32_32_16 (ChainAt.cons partLemon690k32_32_17 (ChainAt.cons partLemon690k32_32_18 (ChainAt.cons partLemon690k32_32_19 (ChainAt.cons partLemon690k32_32_20 (ChainAt.cons partLemon690k32_32_21 (ChainAt.endAt partLemon690k32_32_22))))))))))))))))))))))

private theorem partLemon690k32_35_0 : entry policyLemon690k32 35 38 254000 167199 3 1 = true := by decide +kernel

private theorem partLemon690k32_35_1 : entry policyLemon690k32 35 38 167199 143404 4 1 = true := by decide +kernel

private theorem partLemon690k32_35_2 : entry policyLemon690k32 35 38 143404 125169 5 0 = true := by decide +kernel

private theorem partLemon690k32_35_3 : entry policyLemon690k32 35 38 125169 115336 5 0 = true := by decide +kernel

private theorem partLemon690k32_35_4 : entry policyLemon690k32 35 38 115336 98626 5 0 = true := by decide +kernel

private theorem partLemon690k32_35_5 : entry policyLemon690k32 35 38 98626 82579 5 0 = true := by decide +kernel

private theorem partLemon690k32_35_6 : entry policyLemon690k32 35 38 82579 70527 5 0 = true := by decide +kernel

private theorem partLemon690k32_35_7 : entry policyLemon690k32 35 38 70527 61244 5 0 = true := by decide +kernel

private theorem partLemon690k32_35_8 : entry policyLemon690k32 35 38 61244 53748 5 0 = true := by decide +kernel

private theorem partLemon690k32_35_9 : entry policyLemon690k32 35 38 53748 47398 5 0 = true := by decide +kernel

private theorem partLemon690k32_35_10 : entry policyLemon690k32 35 38 47398 41330 5 0 = true := by decide +kernel

private theorem partLemon690k32_35_11 : entry policyLemon690k32 35 38 41330 35726 5 0 = true := by decide +kernel

private theorem partLemon690k32_35_12 : entry policyLemon690k32 35 38 35726 31244 4 0 = true := by decide +kernel

private theorem partLemon690k32_35_13 : entry policyLemon690k32 35 38 31244 26217 4 0 = true := by decide +kernel

private theorem partLemon690k32_35_14 : entry policyLemon690k32 35 38 26217 21029 4 0 = true := by decide +kernel

private theorem partLemon690k32_35_15 : entry policyLemon690k32 35 38 21029 15545 4 0 = true := by decide +kernel

private theorem partLemon690k32_35_16 : entry policyLemon690k32 35 38 15545 7020 4 0 = true := by decide +kernel

private theorem partLemon690k32_35_17 : entry policyLemon690k32 35 38 7020 1748 2 0 = true := by decide +kernel

private theorem partLemon690k32_35_18 : entry policyLemon690k32 35 38 1748 0 1 1 = true := by decide +kernel

theorem cLemon690k32_35 : Covers policyLemon690k32 35 38 :=
  ChainAt.cons partLemon690k32_35_0 (ChainAt.cons partLemon690k32_35_1 (ChainAt.cons partLemon690k32_35_2 (ChainAt.cons partLemon690k32_35_3 (ChainAt.cons partLemon690k32_35_4 (ChainAt.cons partLemon690k32_35_5 (ChainAt.cons partLemon690k32_35_6 (ChainAt.cons partLemon690k32_35_7 (ChainAt.cons partLemon690k32_35_8 (ChainAt.cons partLemon690k32_35_9 (ChainAt.cons partLemon690k32_35_10 (ChainAt.cons partLemon690k32_35_11 (ChainAt.cons partLemon690k32_35_12 (ChainAt.cons partLemon690k32_35_13 (ChainAt.cons partLemon690k32_35_14 (ChainAt.cons partLemon690k32_35_15 (ChainAt.cons partLemon690k32_35_16 (ChainAt.cons partLemon690k32_35_17 (ChainAt.endAt partLemon690k32_35_18))))))))))))))))))

theorem tableLemon690k32 : Table policyLemon690k32 32 38 := by
  intro h hh hm
  by_cases h32 : h ≤ 34
  · exact ⟨_,_,by omega,h32,cLemon690k32_32⟩
  exact ⟨_,_,by omega,by omega,cLemon690k32_35⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
