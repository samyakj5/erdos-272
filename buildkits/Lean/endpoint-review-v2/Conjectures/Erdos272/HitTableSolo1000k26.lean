module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1099 with witness sizes from 26 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policySolo1000k26 : Mid.Policy := ⟨1000, 1099, 8, 5, 8379, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSolo1000k26_26_0 : entry policySolo1000k26 26 27 254000 168500 1 1 = true := by decide +kernel

private theorem partSolo1000k26_26_1 : entry policySolo1000k26 26 27 168500 102928 2 1 = true := by decide +kernel

private theorem partSolo1000k26_26_2 : entry policySolo1000k26 26 27 102928 67352 3 1 = true := by decide +kernel

private theorem partSolo1000k26_26_3 : entry policySolo1000k26 26 27 67352 48455 4 1 = true := by decide +kernel

private theorem partSolo1000k26_26_4 : entry policySolo1000k26 26 27 48455 40248 4 1 = true := by decide +kernel

private theorem partSolo1000k26_26_5 : entry policySolo1000k26 26 27 40248 34537 5 1 = true := by decide +kernel

private theorem partSolo1000k26_26_6 : entry policySolo1000k26 26 27 34537 30959 5 1 = true := by decide +kernel

private theorem partSolo1000k26_26_7 : entry policySolo1000k26 26 27 30959 28491 5 1 = true := by decide +kernel

private theorem partSolo1000k26_26_8 : entry policySolo1000k26 26 27 28491 26790 5 1 = true := by decide +kernel

private theorem partSolo1000k26_26_9 : entry policySolo1000k26 26 27 26790 25521 5 1 = true := by decide +kernel

private theorem partSolo1000k26_26_10 : entry policySolo1000k26 26 27 25521 24053 5 0 = true := by decide +kernel

private theorem partSolo1000k26_26_11 : entry policySolo1000k26 26 27 24053 21350 5 0 = true := by decide +kernel

private theorem partSolo1000k26_26_12 : entry policySolo1000k26 26 27 21350 17615 4 0 = true := by decide +kernel

private theorem partSolo1000k26_26_13 : entry policySolo1000k26 26 27 17615 10313 4 0 = true := by decide +kernel

private theorem partSolo1000k26_26_14 : entry policySolo1000k26 26 27 10313 0 3 0 = true := by decide +kernel

theorem cSolo1000k26_26 : Covers policySolo1000k26 26 27 :=
  ChainAt.cons partSolo1000k26_26_0 (ChainAt.cons partSolo1000k26_26_1 (ChainAt.cons partSolo1000k26_26_2 (ChainAt.cons partSolo1000k26_26_3 (ChainAt.cons partSolo1000k26_26_4 (ChainAt.cons partSolo1000k26_26_5 (ChainAt.cons partSolo1000k26_26_6 (ChainAt.cons partSolo1000k26_26_7 (ChainAt.cons partSolo1000k26_26_8 (ChainAt.cons partSolo1000k26_26_9 (ChainAt.cons partSolo1000k26_26_10 (ChainAt.cons partSolo1000k26_26_11 (ChainAt.cons partSolo1000k26_26_12 (ChainAt.cons partSolo1000k26_26_13 (ChainAt.endAt partSolo1000k26_26_14))))))))))))))

private theorem partSolo1000k26_28_0 : entry policySolo1000k26 28 28 254000 200500 1 1 = true := by decide +kernel

private theorem partSolo1000k26_28_1 : entry policySolo1000k26 28 28 200500 119068 2 1 = true := by decide +kernel

private theorem partSolo1000k26_28_2 : entry policySolo1000k26 28 28 119068 83444 3 1 = true := by decide +kernel

private theorem partSolo1000k26_28_3 : entry policySolo1000k26 28 28 83444 59344 4 1 = true := by decide +kernel

private theorem partSolo1000k26_28_4 : entry policySolo1000k26 28 28 59344 50254 4 1 = true := by decide +kernel

private theorem partSolo1000k26_28_5 : entry policySolo1000k26 28 28 50254 42844 5 1 = true := by decide +kernel

private theorem partSolo1000k26_28_6 : entry policySolo1000k26 28 28 42844 38988 5 1 = true := by decide +kernel

private theorem partSolo1000k26_28_7 : entry policySolo1000k26 28 28 38988 36907 5 1 = true := by decide +kernel

private theorem partSolo1000k26_28_8 : entry policySolo1000k26 28 28 36907 34356 5 0 = true := by decide +kernel

private theorem partSolo1000k26_28_9 : entry policySolo1000k26 28 28 34356 30788 5 0 = true := by decide +kernel

private theorem partSolo1000k26_28_10 : entry policySolo1000k26 28 28 30788 25644 5 0 = true := by decide +kernel

private theorem partSolo1000k26_28_11 : entry policySolo1000k26 28 28 25644 19462 4 0 = true := by decide +kernel

private theorem partSolo1000k26_28_12 : entry policySolo1000k26 28 28 19462 8702 4 0 = true := by decide +kernel

private theorem partSolo1000k26_28_13 : entry policySolo1000k26 28 28 8702 0 2 0 = true := by decide +kernel

theorem cSolo1000k26_28 : Covers policySolo1000k26 28 28 :=
  ChainAt.cons partSolo1000k26_28_0 (ChainAt.cons partSolo1000k26_28_1 (ChainAt.cons partSolo1000k26_28_2 (ChainAt.cons partSolo1000k26_28_3 (ChainAt.cons partSolo1000k26_28_4 (ChainAt.cons partSolo1000k26_28_5 (ChainAt.cons partSolo1000k26_28_6 (ChainAt.cons partSolo1000k26_28_7 (ChainAt.cons partSolo1000k26_28_8 (ChainAt.cons partSolo1000k26_28_9 (ChainAt.cons partSolo1000k26_28_10 (ChainAt.cons partSolo1000k26_28_11 (ChainAt.cons partSolo1000k26_28_12 (ChainAt.endAt partSolo1000k26_28_13)))))))))))))

theorem tableSolo1000k26 : Table policySolo1000k26 26 28 := by
  intro h hh hm
  by_cases h26 : h ≤ 27
  · exact ⟨_,_,by omega,h26,cSolo1000k26_26⟩
  exact ⟨_,_,by omega,by omega,cSolo1000k26_28⟩

end Conjectures.Erdos272.ShortBound.HitCheck
