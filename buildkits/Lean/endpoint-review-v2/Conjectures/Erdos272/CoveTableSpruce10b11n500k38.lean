module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 537 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce10b11n500k38 : Mid.Policy := ⟨500, 537, 38, 12, 18701, 81994, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSpruce10b11n500k38_38_0 : entry policySpruce10b11n500k38 38 38 254000 178006 1 1 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_1 : entry policySpruce10b11n500k38 38 38 178006 116717 2 1 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_2 : entry policySpruce10b11n500k38 38 38 116717 89288 3 1 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_3 : entry policySpruce10b11n500k38 38 38 89288 72413 4 998 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_4 : entry policySpruce10b11n500k38 38 38 72413 64203 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_5 : entry policySpruce10b11n500k38 38 38 64203 58473 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_6 : entry policySpruce10b11n500k38 38 38 58473 54433 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_7 : entry policySpruce10b11n500k38 38 38 54433 50945 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_8 : entry policySpruce10b11n500k38 38 38 50945 46672 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_9 : entry policySpruce10b11n500k38 38 38 46672 43429 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_10 : entry policySpruce10b11n500k38 38 38 43429 40892 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_11 : entry policySpruce10b11n500k38 38 38 40892 38153 5 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_12 : entry policySpruce10b11n500k38 38 38 38153 36116 5 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_13 : entry policySpruce10b11n500k38 38 38 36116 34530 5 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_14 : entry policySpruce10b11n500k38 38 38 34530 33353 5 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_15 : entry policySpruce10b11n500k38 38 38 33353 32413 5 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_16 : entry policySpruce10b11n500k38 38 38 32413 31706 5 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_17 : entry policySpruce10b11n500k38 38 38 31706 31195 5 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_18 : entry policySpruce10b11n500k38 38 38 31195 30806 5 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_19 : entry policySpruce10b11n500k38 38 38 30806 30529 5 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_20 : entry policySpruce10b11n500k38 38 38 30529 30232 5 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_21 : entry policySpruce10b11n500k38 38 38 30232 30016 5 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_22 : entry policySpruce10b11n500k38 38 38 30016 29854 5 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_23 : entry policySpruce10b11n500k38 38 38 29854 29720 5 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_24 : entry policySpruce10b11n500k38 38 38 29720 28996 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_25 : entry policySpruce10b11n500k38 38 38 28996 28397 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_26 : entry policySpruce10b11n500k38 38 38 28397 27908 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_27 : entry policySpruce10b11n500k38 38 38 27908 26526 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_28 : entry policySpruce10b11n500k38 38 38 26526 25274 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_29 : entry policySpruce10b11n500k38 38 38 25274 23100 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_30 : entry policySpruce10b11n500k38 38 38 23100 20970 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_31 : entry policySpruce10b11n500k38 38 38 20970 18900 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_32 : entry policySpruce10b11n500k38 38 38 18900 16798 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_33 : entry policySpruce10b11n500k38 38 38 16798 14649 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_34 : entry policySpruce10b11n500k38 38 38 14649 12435 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_35 : entry policySpruce10b11n500k38 38 38 12435 9972 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_36 : entry policySpruce10b11n500k38 38 38 9972 7137 4 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_37 : entry policySpruce10b11n500k38 38 38 7137 4378 3 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_38 : entry policySpruce10b11n500k38 38 38 4378 340 3 0 = true := by decide +kernel

private theorem partSpruce10b11n500k38_38_39 : entry policySpruce10b11n500k38 38 38 340 0 1 1 = true := by decide +kernel

theorem cSpruce10b11n500k38_38 : Covers policySpruce10b11n500k38 38 38 :=
  ChainAt.cons partSpruce10b11n500k38_38_0 (ChainAt.cons partSpruce10b11n500k38_38_1 (ChainAt.cons partSpruce10b11n500k38_38_2 (ChainAt.cons partSpruce10b11n500k38_38_3 (ChainAt.cons partSpruce10b11n500k38_38_4 (ChainAt.cons partSpruce10b11n500k38_38_5 (ChainAt.cons partSpruce10b11n500k38_38_6 (ChainAt.cons partSpruce10b11n500k38_38_7 (ChainAt.cons partSpruce10b11n500k38_38_8 (ChainAt.cons partSpruce10b11n500k38_38_9 (ChainAt.cons partSpruce10b11n500k38_38_10 (ChainAt.cons partSpruce10b11n500k38_38_11 (ChainAt.cons partSpruce10b11n500k38_38_12 (ChainAt.cons partSpruce10b11n500k38_38_13 (ChainAt.cons partSpruce10b11n500k38_38_14 (ChainAt.cons partSpruce10b11n500k38_38_15 (ChainAt.cons partSpruce10b11n500k38_38_16 (ChainAt.cons partSpruce10b11n500k38_38_17 (ChainAt.cons partSpruce10b11n500k38_38_18 (ChainAt.cons partSpruce10b11n500k38_38_19 (ChainAt.cons partSpruce10b11n500k38_38_20 (ChainAt.cons partSpruce10b11n500k38_38_21 (ChainAt.cons partSpruce10b11n500k38_38_22 (ChainAt.cons partSpruce10b11n500k38_38_23 (ChainAt.cons partSpruce10b11n500k38_38_24 (ChainAt.cons partSpruce10b11n500k38_38_25 (ChainAt.cons partSpruce10b11n500k38_38_26 (ChainAt.cons partSpruce10b11n500k38_38_27 (ChainAt.cons partSpruce10b11n500k38_38_28 (ChainAt.cons partSpruce10b11n500k38_38_29 (ChainAt.cons partSpruce10b11n500k38_38_30 (ChainAt.cons partSpruce10b11n500k38_38_31 (ChainAt.cons partSpruce10b11n500k38_38_32 (ChainAt.cons partSpruce10b11n500k38_38_33 (ChainAt.cons partSpruce10b11n500k38_38_34 (ChainAt.cons partSpruce10b11n500k38_38_35 (ChainAt.cons partSpruce10b11n500k38_38_36 (ChainAt.cons partSpruce10b11n500k38_38_37 (ChainAt.cons partSpruce10b11n500k38_38_38 (ChainAt.endAt partSpruce10b11n500k38_38_39)))))))))))))))))))))))))))))))))))))))

theorem tableSpruce10b11n500k38 : Table policySpruce10b11n500k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce10b11n500k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
