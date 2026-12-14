module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1199 with witness sizes from 34 to 39. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policySoloCell1100k34 : Mid.Policy := ⟨1100, 1199, 7, 5, 11258, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSoloCell1100k34_34_0 : entry policySoloCell1100k34 34 39 254000 190286 5 2 = true := by decide +kernel

private theorem partSoloCell1100k34_34_1 : entry policySoloCell1100k34 34 39 190286 181310 7 2 = true := by decide +kernel

private theorem partSoloCell1100k34_34_2 : entry policySoloCell1100k34 34 39 181310 178701 7 2 = true := by decide +kernel

private theorem partSoloCell1100k34_34_3 : entry policySoloCell1100k34 34 39 178701 159833 7 4 = true := by decide +kernel

private theorem partSoloCell1100k34_34_4 : entry policySoloCell1100k34 34 39 159833 150563 7 6 = true := by decide +kernel

private theorem partSoloCell1100k34_34_5 : entry policySoloCell1100k34 34 39 150563 140826 6 9 = true := by decide +kernel

private theorem partSoloCell1100k34_34_6 : entry policySoloCell1100k34 34 39 140826 135211 6 9 = true := by decide +kernel

private theorem partSoloCell1100k34_34_7 : entry policySoloCell1100k34 34 39 135211 129688 6 14 = true := by decide +kernel

private theorem partSoloCell1100k34_34_8 : entry policySoloCell1100k34 34 39 129688 124031 6 21 = true := by decide +kernel

private theorem partSoloCell1100k34_34_9 : entry policySoloCell1100k34 34 39 124031 116243 6 14 = true := by decide +kernel

private theorem partSoloCell1100k34_34_10 : entry policySoloCell1100k34 34 39 116243 110684 6 9 = true := by decide +kernel

private theorem partSoloCell1100k34_34_11 : entry policySoloCell1100k34 34 39 110684 102831 6 14 = true := by decide +kernel

private theorem partSoloCell1100k34_34_12 : entry policySoloCell1100k34 34 39 102831 96221 6 14 = true := by decide +kernel

private theorem partSoloCell1100k34_34_13 : entry policySoloCell1100k34 34 39 96221 90690 6 14 = true := by decide +kernel

private theorem partSoloCell1100k34_34_14 : entry policySoloCell1100k34 34 39 90690 85955 6 14 = true := by decide +kernel

private theorem partSoloCell1100k34_34_15 : entry policySoloCell1100k34 34 39 85955 79873 6 21 = true := by decide +kernel

private theorem partSoloCell1100k34_34_16 : entry policySoloCell1100k34 34 39 79873 74597 6 21 = true := by decide +kernel

private theorem partSoloCell1100k34_34_17 : entry policySoloCell1100k34 34 39 74597 69956 6 21 = true := by decide +kernel

private theorem partSoloCell1100k34_34_18 : entry policySoloCell1100k34 34 39 69956 65879 6 21 = true := by decide +kernel

private theorem partSoloCell1100k34_34_19 : entry policySoloCell1100k34 34 39 65879 61876 6 21 = true := by decide +kernel

private theorem partSoloCell1100k34_34_20 : entry policySoloCell1100k34 34 39 61876 58421 6 21 = true := by decide +kernel

private theorem partSoloCell1100k34_34_21 : entry policySoloCell1100k34 34 39 58421 55786 5 21 = true := by decide +kernel

private theorem partSoloCell1100k34_34_22 : entry policySoloCell1100k34 34 39 55786 52734 5 21 = true := by decide +kernel

private theorem partSoloCell1100k34_34_23 : entry policySoloCell1100k34 34 39 52734 49288 5 21 = true := by decide +kernel

private theorem partSoloCell1100k34_34_24 : entry policySoloCell1100k34 34 39 49288 46009 5 21 = true := by decide +kernel

private theorem partSoloCell1100k34_34_25 : entry policySoloCell1100k34 34 39 46009 42888 5 21 = true := by decide +kernel

private theorem partSoloCell1100k34_34_26 : entry policySoloCell1100k34 34 39 42888 39748 5 21 = true := by decide +kernel

private theorem partSoloCell1100k34_34_27 : entry policySoloCell1100k34 34 39 39748 35881 5 21 = true := by decide +kernel

private theorem partSoloCell1100k34_34_28 : entry policySoloCell1100k34 34 39 35881 30350 5 21 = true := by decide +kernel

private theorem partSoloCell1100k34_34_29 : entry policySoloCell1100k34 34 39 30350 24269 5 21 = true := by decide +kernel

private theorem partSoloCell1100k34_34_30 : entry policySoloCell1100k34 34 39 24269 16819 5 14 = true := by decide +kernel

private theorem partSoloCell1100k34_34_31 : entry policySoloCell1100k34 34 39 16819 8196 4 14 = true := by decide +kernel

private theorem partSoloCell1100k34_34_32 : entry policySoloCell1100k34 34 39 8196 186 3 9 = true := by decide +kernel

private theorem partSoloCell1100k34_34_33 : entry policySoloCell1100k34 34 39 186 0 1 2 = true := by decide +kernel

theorem cSoloCell1100k34_34 : Covers policySoloCell1100k34 34 39 :=
  ChainAt.cons partSoloCell1100k34_34_0 (ChainAt.cons partSoloCell1100k34_34_1 (ChainAt.cons partSoloCell1100k34_34_2 (ChainAt.cons partSoloCell1100k34_34_3 (ChainAt.cons partSoloCell1100k34_34_4 (ChainAt.cons partSoloCell1100k34_34_5 (ChainAt.cons partSoloCell1100k34_34_6 (ChainAt.cons partSoloCell1100k34_34_7 (ChainAt.cons partSoloCell1100k34_34_8 (ChainAt.cons partSoloCell1100k34_34_9 (ChainAt.cons partSoloCell1100k34_34_10 (ChainAt.cons partSoloCell1100k34_34_11 (ChainAt.cons partSoloCell1100k34_34_12 (ChainAt.cons partSoloCell1100k34_34_13 (ChainAt.cons partSoloCell1100k34_34_14 (ChainAt.cons partSoloCell1100k34_34_15 (ChainAt.cons partSoloCell1100k34_34_16 (ChainAt.cons partSoloCell1100k34_34_17 (ChainAt.cons partSoloCell1100k34_34_18 (ChainAt.cons partSoloCell1100k34_34_19 (ChainAt.cons partSoloCell1100k34_34_20 (ChainAt.cons partSoloCell1100k34_34_21 (ChainAt.cons partSoloCell1100k34_34_22 (ChainAt.cons partSoloCell1100k34_34_23 (ChainAt.cons partSoloCell1100k34_34_24 (ChainAt.cons partSoloCell1100k34_34_25 (ChainAt.cons partSoloCell1100k34_34_26 (ChainAt.cons partSoloCell1100k34_34_27 (ChainAt.cons partSoloCell1100k34_34_28 (ChainAt.cons partSoloCell1100k34_34_29 (ChainAt.cons partSoloCell1100k34_34_30 (ChainAt.cons partSoloCell1100k34_34_31 (ChainAt.cons partSoloCell1100k34_34_32 (ChainAt.endAt partSoloCell1100k34_34_33)))))))))))))))))))))))))))))))))

theorem tableSoloCell1100k34 : Table policySoloCell1100k34 34 39 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSoloCell1100k34_34⟩

end Conjectures.Erdos272.ShortBound.Ascent
