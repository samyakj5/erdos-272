module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 518 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce8b8n500k38 : Mid.Policy := ⟨500, 518, 38, 9, 18468, 79177, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSpruce8b8n500k38_38_0 : entry policySpruce8b8n500k38 38 38 254000 78823 1 1 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_1 : entry policySpruce8b8n500k38 38 38 78823 48786 2 998 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_2 : entry policySpruce8b8n500k38 38 38 48786 34750 3 998 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_3 : entry policySpruce8b8n500k38 38 38 34750 28265 4 998 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_4 : entry policySpruce8b8n500k38 38 38 28265 24504 4 998 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_5 : entry policySpruce8b8n500k38 38 38 24504 21093 5 998 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_6 : entry policySpruce8b8n500k38 38 38 21093 19471 5 998 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_7 : entry policySpruce8b8n500k38 38 38 19471 18767 5 998 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_8 : entry policySpruce8b8n500k38 38 38 18767 18395 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_9 : entry policySpruce8b8n500k38 38 38 18395 18055 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_10 : entry policySpruce8b8n500k38 38 38 18055 17657 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_11 : entry policySpruce8b8n500k38 38 38 17657 17267 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_12 : entry policySpruce8b8n500k38 38 38 17267 16904 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_13 : entry policySpruce8b8n500k38 38 38 16904 16562 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_14 : entry policySpruce8b8n500k38 38 38 16562 16219 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_15 : entry policySpruce8b8n500k38 38 38 16219 15837 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_16 : entry policySpruce8b8n500k38 38 38 15837 15452 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_17 : entry policySpruce8b8n500k38 38 38 15452 15077 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_18 : entry policySpruce8b8n500k38 38 38 15077 14707 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_19 : entry policySpruce8b8n500k38 38 38 14707 14341 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_20 : entry policySpruce8b8n500k38 38 38 14341 13933 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_21 : entry policySpruce8b8n500k38 38 38 13933 13480 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_22 : entry policySpruce8b8n500k38 38 38 13480 12960 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_23 : entry policySpruce8b8n500k38 38 38 12960 12418 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_24 : entry policySpruce8b8n500k38 38 38 12418 11811 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_25 : entry policySpruce8b8n500k38 38 38 11811 11157 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_26 : entry policySpruce8b8n500k38 38 38 11157 10473 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_27 : entry policySpruce8b8n500k38 38 38 10473 9653 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_28 : entry policySpruce8b8n500k38 38 38 9653 8762 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_29 : entry policySpruce8b8n500k38 38 38 8762 7766 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_30 : entry policySpruce8b8n500k38 38 38 7766 6617 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_31 : entry policySpruce8b8n500k38 38 38 6617 5238 4 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_32 : entry policySpruce8b8n500k38 38 38 5238 3743 3 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_33 : entry policySpruce8b8n500k38 38 38 3743 1520 3 0 = true := by decide +kernel

private theorem partSpruce8b8n500k38_38_34 : entry policySpruce8b8n500k38 38 38 1520 0 2 0 = true := by decide +kernel

theorem cSpruce8b8n500k38_38 : Covers policySpruce8b8n500k38 38 38 :=
  ChainAt.cons partSpruce8b8n500k38_38_0 (ChainAt.cons partSpruce8b8n500k38_38_1 (ChainAt.cons partSpruce8b8n500k38_38_2 (ChainAt.cons partSpruce8b8n500k38_38_3 (ChainAt.cons partSpruce8b8n500k38_38_4 (ChainAt.cons partSpruce8b8n500k38_38_5 (ChainAt.cons partSpruce8b8n500k38_38_6 (ChainAt.cons partSpruce8b8n500k38_38_7 (ChainAt.cons partSpruce8b8n500k38_38_8 (ChainAt.cons partSpruce8b8n500k38_38_9 (ChainAt.cons partSpruce8b8n500k38_38_10 (ChainAt.cons partSpruce8b8n500k38_38_11 (ChainAt.cons partSpruce8b8n500k38_38_12 (ChainAt.cons partSpruce8b8n500k38_38_13 (ChainAt.cons partSpruce8b8n500k38_38_14 (ChainAt.cons partSpruce8b8n500k38_38_15 (ChainAt.cons partSpruce8b8n500k38_38_16 (ChainAt.cons partSpruce8b8n500k38_38_17 (ChainAt.cons partSpruce8b8n500k38_38_18 (ChainAt.cons partSpruce8b8n500k38_38_19 (ChainAt.cons partSpruce8b8n500k38_38_20 (ChainAt.cons partSpruce8b8n500k38_38_21 (ChainAt.cons partSpruce8b8n500k38_38_22 (ChainAt.cons partSpruce8b8n500k38_38_23 (ChainAt.cons partSpruce8b8n500k38_38_24 (ChainAt.cons partSpruce8b8n500k38_38_25 (ChainAt.cons partSpruce8b8n500k38_38_26 (ChainAt.cons partSpruce8b8n500k38_38_27 (ChainAt.cons partSpruce8b8n500k38_38_28 (ChainAt.cons partSpruce8b8n500k38_38_29 (ChainAt.cons partSpruce8b8n500k38_38_30 (ChainAt.cons partSpruce8b8n500k38_38_31 (ChainAt.cons partSpruce8b8n500k38_38_32 (ChainAt.cons partSpruce8b8n500k38_38_33 (ChainAt.endAt partSpruce8b8n500k38_38_34))))))))))))))))))))))))))))))))))

theorem tableSpruce8b8n500k38 : Table policySpruce8b8n500k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce8b8n500k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
