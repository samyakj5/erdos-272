module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 739 with witness sizes from 29 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyLemon690k29 : Mid.Policy := ⟨690, 739, 2, 1, 12650, 88000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partLemon690k29_29_0 : entry policyLemon690k29 29 29 254000 198957 1 1 = true := by decide +kernel

private theorem partLemon690k29_29_1 : entry policyLemon690k29 29 29 198957 122402 2 1 = true := by decide +kernel

private theorem partLemon690k29_29_2 : entry policyLemon690k29 29 29 122402 91688 3 1 = true := by decide +kernel

private theorem partLemon690k29_29_3 : entry policyLemon690k29 29 29 91688 66914 4 998 = true := by decide +kernel

private theorem partLemon690k29_29_4 : entry policyLemon690k29 29 29 66914 55823 5 998 = true := by decide +kernel

private theorem partLemon690k29_29_5 : entry policyLemon690k29 29 29 55823 51004 5 998 = true := by decide +kernel

private theorem partLemon690k29_29_6 : entry policyLemon690k29 29 29 51004 48755 5 998 = true := by decide +kernel

private theorem partLemon690k29_29_7 : entry policyLemon690k29 29 29 48755 47549 5 0 = true := by decide +kernel

private theorem partLemon690k29_29_8 : entry policyLemon690k29 29 29 47549 46373 5 0 = true := by decide +kernel

private theorem partLemon690k29_29_9 : entry policyLemon690k29 29 29 46373 45204 5 0 = true := by decide +kernel

private theorem partLemon690k29_29_10 : entry policyLemon690k29 29 29 45204 43394 5 0 = true := by decide +kernel

private theorem partLemon690k29_29_11 : entry policyLemon690k29 29 29 43394 41601 5 0 = true := by decide +kernel

private theorem partLemon690k29_29_12 : entry policyLemon690k29 29 29 41601 39156 5 0 = true := by decide +kernel

private theorem partLemon690k29_29_13 : entry policyLemon690k29 29 29 39156 36634 5 0 = true := by decide +kernel

private theorem partLemon690k29_29_14 : entry policyLemon690k29 29 29 36634 33502 5 0 = true := by decide +kernel

private theorem partLemon690k29_29_15 : entry policyLemon690k29 29 29 33502 29531 5 0 = true := by decide +kernel

private theorem partLemon690k29_29_16 : entry policyLemon690k29 29 29 29531 25414 4 0 = true := by decide +kernel

private theorem partLemon690k29_29_17 : entry policyLemon690k29 29 29 25414 18921 4 0 = true := by decide +kernel

private theorem partLemon690k29_29_18 : entry policyLemon690k29 29 29 18921 10166 4 0 = true := by decide +kernel

private theorem partLemon690k29_29_19 : entry policyLemon690k29 29 29 10166 4502 2 0 = true := by decide +kernel

private theorem partLemon690k29_29_20 : entry policyLemon690k29 29 29 4502 0 2 0 = true := by decide +kernel

theorem cLemon690k29_29 : Covers policyLemon690k29 29 29 :=
  ChainAt.cons partLemon690k29_29_0 (ChainAt.cons partLemon690k29_29_1 (ChainAt.cons partLemon690k29_29_2 (ChainAt.cons partLemon690k29_29_3 (ChainAt.cons partLemon690k29_29_4 (ChainAt.cons partLemon690k29_29_5 (ChainAt.cons partLemon690k29_29_6 (ChainAt.cons partLemon690k29_29_7 (ChainAt.cons partLemon690k29_29_8 (ChainAt.cons partLemon690k29_29_9 (ChainAt.cons partLemon690k29_29_10 (ChainAt.cons partLemon690k29_29_11 (ChainAt.cons partLemon690k29_29_12 (ChainAt.cons partLemon690k29_29_13 (ChainAt.cons partLemon690k29_29_14 (ChainAt.cons partLemon690k29_29_15 (ChainAt.cons partLemon690k29_29_16 (ChainAt.cons partLemon690k29_29_17 (ChainAt.cons partLemon690k29_29_18 (ChainAt.cons partLemon690k29_29_19 (ChainAt.endAt partLemon690k29_29_20))))))))))))))))))))

private theorem partLemon690k29_30_0 : entry policyLemon690k29 30 30 254000 200407 1 1 = true := by decide +kernel

private theorem partLemon690k29_30_1 : entry policyLemon690k29 30 30 200407 122800 2 1 = true := by decide +kernel

private theorem partLemon690k29_30_2 : entry policyLemon690k29 30 30 122800 91486 3 1 = true := by decide +kernel

private theorem partLemon690k29_30_3 : entry policyLemon690k29 30 30 91486 66975 4 998 = true := by decide +kernel

private theorem partLemon690k29_30_4 : entry policyLemon690k29 30 30 66975 56002 5 998 = true := by decide +kernel

private theorem partLemon690k29_30_5 : entry policyLemon690k29 30 30 56002 51396 5 998 = true := by decide +kernel

private theorem partLemon690k29_30_6 : entry policyLemon690k29 30 30 51396 48137 5 0 = true := by decide +kernel

private theorem partLemon690k29_30_7 : entry policyLemon690k29 30 30 48137 44471 5 0 = true := by decide +kernel

private theorem partLemon690k29_30_8 : entry policyLemon690k29 30 30 44471 40338 5 0 = true := by decide +kernel

private theorem partLemon690k29_30_9 : entry policyLemon690k29 30 30 40338 35775 5 0 = true := by decide +kernel

private theorem partLemon690k29_30_10 : entry policyLemon690k29 30 30 35775 30565 5 0 = true := by decide +kernel

private theorem partLemon690k29_30_11 : entry policyLemon690k29 30 30 30565 25494 4 0 = true := by decide +kernel

private theorem partLemon690k29_30_12 : entry policyLemon690k29 30 30 25494 18013 4 0 = true := by decide +kernel

private theorem partLemon690k29_30_13 : entry policyLemon690k29 30 30 18013 8285 4 0 = true := by decide +kernel

private theorem partLemon690k29_30_14 : entry policyLemon690k29 30 30 8285 0 2 0 = true := by decide +kernel

theorem cLemon690k29_30 : Covers policyLemon690k29 30 30 :=
  ChainAt.cons partLemon690k29_30_0 (ChainAt.cons partLemon690k29_30_1 (ChainAt.cons partLemon690k29_30_2 (ChainAt.cons partLemon690k29_30_3 (ChainAt.cons partLemon690k29_30_4 (ChainAt.cons partLemon690k29_30_5 (ChainAt.cons partLemon690k29_30_6 (ChainAt.cons partLemon690k29_30_7 (ChainAt.cons partLemon690k29_30_8 (ChainAt.cons partLemon690k29_30_9 (ChainAt.cons partLemon690k29_30_10 (ChainAt.cons partLemon690k29_30_11 (ChainAt.cons partLemon690k29_30_12 (ChainAt.cons partLemon690k29_30_13 (ChainAt.endAt partLemon690k29_30_14))))))))))))))

private theorem partLemon690k29_31_0 : entry policyLemon690k29 31 31 254000 141843 2 1 = true := by decide +kernel

private theorem partLemon690k29_31_1 : entry policyLemon690k29 31 31 141843 112023 3 1 = true := by decide +kernel

private theorem partLemon690k29_31_2 : entry policyLemon690k29 31 31 112023 87714 4 1 = true := by decide +kernel

private theorem partLemon690k29_31_3 : entry policyLemon690k29 31 31 87714 76089 4 998 = true := by decide +kernel

private theorem partLemon690k29_31_4 : entry policyLemon690k29 31 31 76089 67918 5 998 = true := by decide +kernel

private theorem partLemon690k29_31_5 : entry policyLemon690k29 31 31 67918 61774 5 0 = true := by decide +kernel

private theorem partLemon690k29_31_6 : entry policyLemon690k29 31 31 61774 56012 5 0 = true := by decide +kernel

private theorem partLemon690k29_31_7 : entry policyLemon690k29 31 31 56012 50786 5 0 = true := by decide +kernel

private theorem partLemon690k29_31_8 : entry policyLemon690k29 31 31 50786 45189 5 0 = true := by decide +kernel

private theorem partLemon690k29_31_9 : entry policyLemon690k29 31 31 45189 39379 5 0 = true := by decide +kernel

private theorem partLemon690k29_31_10 : entry policyLemon690k29 31 31 39379 34596 4 0 = true := by decide +kernel

private theorem partLemon690k29_31_11 : entry policyLemon690k29 31 31 34596 29522 4 0 = true := by decide +kernel

private theorem partLemon690k29_31_12 : entry policyLemon690k29 31 31 29522 22470 4 0 = true := by decide +kernel

private theorem partLemon690k29_31_13 : entry policyLemon690k29 31 31 22470 13388 4 0 = true := by decide +kernel

private theorem partLemon690k29_31_14 : entry policyLemon690k29 31 31 13388 1899 3 0 = true := by decide +kernel

private theorem partLemon690k29_31_15 : entry policyLemon690k29 31 31 1899 0 1 1 = true := by decide +kernel

theorem cLemon690k29_31 : Covers policyLemon690k29 31 31 :=
  ChainAt.cons partLemon690k29_31_0 (ChainAt.cons partLemon690k29_31_1 (ChainAt.cons partLemon690k29_31_2 (ChainAt.cons partLemon690k29_31_3 (ChainAt.cons partLemon690k29_31_4 (ChainAt.cons partLemon690k29_31_5 (ChainAt.cons partLemon690k29_31_6 (ChainAt.cons partLemon690k29_31_7 (ChainAt.cons partLemon690k29_31_8 (ChainAt.cons partLemon690k29_31_9 (ChainAt.cons partLemon690k29_31_10 (ChainAt.cons partLemon690k29_31_11 (ChainAt.cons partLemon690k29_31_12 (ChainAt.cons partLemon690k29_31_13 (ChainAt.cons partLemon690k29_31_14 (ChainAt.endAt partLemon690k29_31_15)))))))))))))))

theorem tableLemon690k29 : Table policyLemon690k29 29 31 := by
  intro h hh hm
  by_cases h29 : h ≤ 29
  · exact ⟨_,_,by omega,h29,cLemon690k29_29⟩
  by_cases h30 : h ≤ 30
  · exact ⟨_,_,by omega,h30,cLemon690k29_30⟩
  exact ⟨_,_,by omega,by omega,cLemon690k29_31⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
