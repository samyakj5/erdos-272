module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 538 through 574 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce7b11n538k38 : Mid.Policy := ⟨538, 574, 38, 12, 17411, 82105, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSpruce7b11n538k38_38_0 : entry policySpruce7b11n538k38 38 38 254000 163769 1 1 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_1 : entry policySpruce7b11n538k38 38 38 163769 105775 2 1 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_2 : entry policySpruce7b11n538k38 38 38 105775 77062 3 998 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_3 : entry policySpruce7b11n538k38 38 38 77062 63608 4 998 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_4 : entry policySpruce7b11n538k38 38 38 63608 57883 4 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_5 : entry policySpruce7b11n538k38 38 38 57883 53813 4 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_6 : entry policySpruce7b11n538k38 38 38 53813 50193 4 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_7 : entry policySpruce7b11n538k38 38 38 50193 46712 4 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_8 : entry policySpruce7b11n538k38 38 38 46712 43249 4 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_9 : entry policySpruce7b11n538k38 38 38 43249 39424 5 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_10 : entry policySpruce7b11n538k38 38 38 39424 36498 5 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_11 : entry policySpruce7b11n538k38 38 38 36498 34229 5 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_12 : entry policySpruce7b11n538k38 38 38 34229 32462 5 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_13 : entry policySpruce7b11n538k38 38 38 32462 31119 5 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_14 : entry policySpruce7b11n538k38 38 38 31119 30042 5 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_15 : entry policySpruce7b11n538k38 38 38 30042 29193 5 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_16 : entry policySpruce7b11n538k38 38 38 29193 28579 5 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_17 : entry policySpruce7b11n538k38 38 38 28579 28033 5 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_18 : entry policySpruce7b11n538k38 38 38 28033 27627 5 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_19 : entry policySpruce7b11n538k38 38 38 27627 26839 4 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_20 : entry policySpruce7b11n538k38 38 38 26839 25926 5 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_21 : entry policySpruce7b11n538k38 38 38 25926 24485 4 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_22 : entry policySpruce7b11n538k38 38 38 24485 22297 4 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_23 : entry policySpruce7b11n538k38 38 38 22297 20051 4 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_24 : entry policySpruce7b11n538k38 38 38 20051 17791 4 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_25 : entry policySpruce7b11n538k38 38 38 17791 15435 4 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_26 : entry policySpruce7b11n538k38 38 38 15435 12967 4 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_27 : entry policySpruce7b11n538k38 38 38 12967 10291 4 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_28 : entry policySpruce7b11n538k38 38 38 10291 7193 4 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_29 : entry policySpruce7b11n538k38 38 38 7193 4324 3 0 = true := by decide +kernel

private theorem partSpruce7b11n538k38_38_30 : entry policySpruce7b11n538k38 38 38 4324 0 3 0 = true := by decide +kernel

theorem cSpruce7b11n538k38_38 : Covers policySpruce7b11n538k38 38 38 :=
  ChainAt.cons partSpruce7b11n538k38_38_0 (ChainAt.cons partSpruce7b11n538k38_38_1 (ChainAt.cons partSpruce7b11n538k38_38_2 (ChainAt.cons partSpruce7b11n538k38_38_3 (ChainAt.cons partSpruce7b11n538k38_38_4 (ChainAt.cons partSpruce7b11n538k38_38_5 (ChainAt.cons partSpruce7b11n538k38_38_6 (ChainAt.cons partSpruce7b11n538k38_38_7 (ChainAt.cons partSpruce7b11n538k38_38_8 (ChainAt.cons partSpruce7b11n538k38_38_9 (ChainAt.cons partSpruce7b11n538k38_38_10 (ChainAt.cons partSpruce7b11n538k38_38_11 (ChainAt.cons partSpruce7b11n538k38_38_12 (ChainAt.cons partSpruce7b11n538k38_38_13 (ChainAt.cons partSpruce7b11n538k38_38_14 (ChainAt.cons partSpruce7b11n538k38_38_15 (ChainAt.cons partSpruce7b11n538k38_38_16 (ChainAt.cons partSpruce7b11n538k38_38_17 (ChainAt.cons partSpruce7b11n538k38_38_18 (ChainAt.cons partSpruce7b11n538k38_38_19 (ChainAt.cons partSpruce7b11n538k38_38_20 (ChainAt.cons partSpruce7b11n538k38_38_21 (ChainAt.cons partSpruce7b11n538k38_38_22 (ChainAt.cons partSpruce7b11n538k38_38_23 (ChainAt.cons partSpruce7b11n538k38_38_24 (ChainAt.cons partSpruce7b11n538k38_38_25 (ChainAt.cons partSpruce7b11n538k38_38_26 (ChainAt.cons partSpruce7b11n538k38_38_27 (ChainAt.cons partSpruce7b11n538k38_38_28 (ChainAt.cons partSpruce7b11n538k38_38_29 (ChainAt.endAt partSpruce7b11n538k38_38_30))))))))))))))))))))))))))))))

theorem tableSpruce7b11n538k38 : Table policySpruce7b11n538k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce7b11n538k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
