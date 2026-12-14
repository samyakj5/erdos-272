module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 518 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce9b9n500k38 : Mid.Policy := ⟨500, 518, 38, 10, 18468, 80618, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSpruce9b9n500k38_38_0 : entry policySpruce9b9n500k38 38 38 254000 107382 1 1 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_1 : entry policySpruce9b9n500k38 38 38 107382 66256 2 998 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_2 : entry policySpruce9b9n500k38 38 38 66256 49532 3 998 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_3 : entry policySpruce9b9n500k38 38 38 49532 39342 4 998 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_4 : entry policySpruce9b9n500k38 38 38 39342 35395 5 998 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_5 : entry policySpruce9b9n500k38 38 38 35395 33927 5 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_6 : entry policySpruce9b9n500k38 38 38 33927 32800 5 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_7 : entry policySpruce9b9n500k38 38 38 32800 32001 5 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_8 : entry policySpruce9b9n500k38 38 38 32001 31426 5 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_9 : entry policySpruce9b9n500k38 38 38 31426 30916 5 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_10 : entry policySpruce9b9n500k38 38 38 30916 30539 5 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_11 : entry policySpruce9b9n500k38 38 38 30539 29468 5 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_12 : entry policySpruce9b9n500k38 38 38 29468 28651 5 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_13 : entry policySpruce9b9n500k38 38 38 28651 27247 4 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_14 : entry policySpruce9b9n500k38 38 38 27247 25994 4 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_15 : entry policySpruce9b9n500k38 38 38 25994 23875 4 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_16 : entry policySpruce9b9n500k38 38 38 23875 21835 4 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_17 : entry policySpruce9b9n500k38 38 38 21835 19937 4 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_18 : entry policySpruce9b9n500k38 38 38 19937 18103 4 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_19 : entry policySpruce9b9n500k38 38 38 18103 16258 4 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_20 : entry policySpruce9b9n500k38 38 38 16258 14437 4 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_21 : entry policySpruce9b9n500k38 38 38 14437 12581 4 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_22 : entry policySpruce9b9n500k38 38 38 12581 10533 4 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_23 : entry policySpruce9b9n500k38 38 38 10533 8272 4 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_24 : entry policySpruce9b9n500k38 38 38 8272 6554 3 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_25 : entry policySpruce9b9n500k38 38 38 6554 4188 3 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_26 : entry policySpruce9b9n500k38 38 38 4188 803 3 0 = true := by decide +kernel

private theorem partSpruce9b9n500k38_38_27 : entry policySpruce9b9n500k38 38 38 803 0 1 1 = true := by decide +kernel

theorem cSpruce9b9n500k38_38 : Covers policySpruce9b9n500k38 38 38 :=
  ChainAt.cons partSpruce9b9n500k38_38_0 (ChainAt.cons partSpruce9b9n500k38_38_1 (ChainAt.cons partSpruce9b9n500k38_38_2 (ChainAt.cons partSpruce9b9n500k38_38_3 (ChainAt.cons partSpruce9b9n500k38_38_4 (ChainAt.cons partSpruce9b9n500k38_38_5 (ChainAt.cons partSpruce9b9n500k38_38_6 (ChainAt.cons partSpruce9b9n500k38_38_7 (ChainAt.cons partSpruce9b9n500k38_38_8 (ChainAt.cons partSpruce9b9n500k38_38_9 (ChainAt.cons partSpruce9b9n500k38_38_10 (ChainAt.cons partSpruce9b9n500k38_38_11 (ChainAt.cons partSpruce9b9n500k38_38_12 (ChainAt.cons partSpruce9b9n500k38_38_13 (ChainAt.cons partSpruce9b9n500k38_38_14 (ChainAt.cons partSpruce9b9n500k38_38_15 (ChainAt.cons partSpruce9b9n500k38_38_16 (ChainAt.cons partSpruce9b9n500k38_38_17 (ChainAt.cons partSpruce9b9n500k38_38_18 (ChainAt.cons partSpruce9b9n500k38_38_19 (ChainAt.cons partSpruce9b9n500k38_38_20 (ChainAt.cons partSpruce9b9n500k38_38_21 (ChainAt.cons partSpruce9b9n500k38_38_22 (ChainAt.cons partSpruce9b9n500k38_38_23 (ChainAt.cons partSpruce9b9n500k38_38_24 (ChainAt.cons partSpruce9b9n500k38_38_25 (ChainAt.cons partSpruce9b9n500k38_38_26 (ChainAt.endAt partSpruce9b9n500k38_38_27)))))))))))))))))))))))))))

theorem tableSpruce9b9n500k38 : Table policySpruce9b9n500k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce9b9n500k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
