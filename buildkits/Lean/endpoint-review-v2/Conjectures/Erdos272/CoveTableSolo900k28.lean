module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 900 through 955 with witness sizes from 28 to 29. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySolo900k28 : Mid.Policy := ⟨900, 955, 8, 5, 9398, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSolo900k28_28_0 : entry policySolo900k28 28 28 254000 232057 1 1 = true := by decide +kernel

private theorem partSolo900k28_28_1 : entry policySolo900k28 28 28 232057 137295 2 1 = true := by decide +kernel

private theorem partSolo900k28_28_2 : entry policySolo900k28 28 28 137295 107819 3 1 = true := by decide +kernel

private theorem partSolo900k28_28_3 : entry policySolo900k28 28 28 107819 72745 4 998 = true := by decide +kernel

private theorem partSolo900k28_28_4 : entry policySolo900k28 28 28 72745 56339 5 998 = true := by decide +kernel

private theorem partSolo900k28_28_5 : entry policySolo900k28 28 28 56339 50198 5 998 = true := by decide +kernel

private theorem partSolo900k28_28_6 : entry policySolo900k28 28 28 50198 45980 6 998 = true := by decide +kernel

private theorem partSolo900k28_28_7 : entry policySolo900k28 28 28 45980 43636 5 0 = true := by decide +kernel

private theorem partSolo900k28_28_8 : entry policySolo900k28 28 28 43636 40891 5 0 = true := by decide +kernel

private theorem partSolo900k28_28_9 : entry policySolo900k28 28 28 40891 37219 5 0 = true := by decide +kernel

private theorem partSolo900k28_28_10 : entry policySolo900k28 28 28 37219 32606 5 0 = true := by decide +kernel

private theorem partSolo900k28_28_11 : entry policySolo900k28 28 28 32606 26596 5 0 = true := by decide +kernel

private theorem partSolo900k28_28_12 : entry policySolo900k28 28 28 26596 19983 4 0 = true := by decide +kernel

private theorem partSolo900k28_28_13 : entry policySolo900k28 28 28 19983 9212 4 0 = true := by decide +kernel

private theorem partSolo900k28_28_14 : entry policySolo900k28 28 28 9212 1204 2 0 = true := by decide +kernel

private theorem partSolo900k28_28_15 : entry policySolo900k28 28 28 1204 0 1 1 = true := by decide +kernel

theorem cSolo900k28_28 : Covers policySolo900k28 28 28 :=
  ChainAt.cons partSolo900k28_28_0 (ChainAt.cons partSolo900k28_28_1 (ChainAt.cons partSolo900k28_28_2 (ChainAt.cons partSolo900k28_28_3 (ChainAt.cons partSolo900k28_28_4 (ChainAt.cons partSolo900k28_28_5 (ChainAt.cons partSolo900k28_28_6 (ChainAt.cons partSolo900k28_28_7 (ChainAt.cons partSolo900k28_28_8 (ChainAt.cons partSolo900k28_28_9 (ChainAt.cons partSolo900k28_28_10 (ChainAt.cons partSolo900k28_28_11 (ChainAt.cons partSolo900k28_28_12 (ChainAt.cons partSolo900k28_28_13 (ChainAt.cons partSolo900k28_28_14 (ChainAt.endAt partSolo900k28_28_15)))))))))))))))

private theorem partSolo900k28_29_0 : entry policySolo900k28 29 29 254000 154487 2 1 = true := by decide +kernel

private theorem partSolo900k28_29_1 : entry policySolo900k28 29 29 154487 119537 3 1 = true := by decide +kernel

private theorem partSolo900k28_29_2 : entry policySolo900k28 29 29 119537 95869 4 1 = true := by decide +kernel

private theorem partSolo900k28_29_3 : entry policySolo900k28 29 29 95869 78202 4 998 = true := by decide +kernel

private theorem partSolo900k28_29_4 : entry policySolo900k28 29 29 78202 65874 5 998 = true := by decide +kernel

private theorem partSolo900k28_29_5 : entry policySolo900k28 29 29 65874 59617 6 998 = true := by decide +kernel

private theorem partSolo900k28_29_6 : entry policySolo900k28 29 29 59617 55791 5 0 = true := by decide +kernel

private theorem partSolo900k28_29_7 : entry policySolo900k28 29 29 55791 51666 5 0 = true := by decide +kernel

private theorem partSolo900k28_29_8 : entry policySolo900k28 29 29 51666 47164 5 0 = true := by decide +kernel

private theorem partSolo900k28_29_9 : entry policySolo900k28 29 29 47164 42137 5 0 = true := by decide +kernel

private theorem partSolo900k28_29_10 : entry policySolo900k28 29 29 42137 36232 5 0 = true := by decide +kernel

private theorem partSolo900k28_29_11 : entry policySolo900k28 29 29 36232 28769 5 0 = true := by decide +kernel

private theorem partSolo900k28_29_12 : entry policySolo900k28 29 29 28769 21173 4 0 = true := by decide +kernel

private theorem partSolo900k28_29_13 : entry policySolo900k28 29 29 21173 9630 4 0 = true := by decide +kernel

private theorem partSolo900k28_29_14 : entry policySolo900k28 29 29 9630 1469 2 0 = true := by decide +kernel

private theorem partSolo900k28_29_15 : entry policySolo900k28 29 29 1469 0 1 1 = true := by decide +kernel

theorem cSolo900k28_29 : Covers policySolo900k28 29 29 :=
  ChainAt.cons partSolo900k28_29_0 (ChainAt.cons partSolo900k28_29_1 (ChainAt.cons partSolo900k28_29_2 (ChainAt.cons partSolo900k28_29_3 (ChainAt.cons partSolo900k28_29_4 (ChainAt.cons partSolo900k28_29_5 (ChainAt.cons partSolo900k28_29_6 (ChainAt.cons partSolo900k28_29_7 (ChainAt.cons partSolo900k28_29_8 (ChainAt.cons partSolo900k28_29_9 (ChainAt.cons partSolo900k28_29_10 (ChainAt.cons partSolo900k28_29_11 (ChainAt.cons partSolo900k28_29_12 (ChainAt.cons partSolo900k28_29_13 (ChainAt.cons partSolo900k28_29_14 (ChainAt.endAt partSolo900k28_29_15)))))))))))))))

theorem tableSolo900k28 : Table policySolo900k28 28 29 := by
  intro h hh hm
  by_cases h28 : h ≤ 28
  · exact ⟨_,_,by omega,h28,cSolo900k28_28⟩
  exact ⟨_,_,by omega,by omega,cSolo900k28_29⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
