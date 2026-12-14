module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1150 with witness sizes from 28 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policySoloCell1100k28 : Mid.Policy := ⟨1100, 1150, 7, 5, 10153, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSoloCell1100k28_28_0 : entry policySoloCell1100k28 28 28 254000 236501 1 1 = true := by decide +kernel

private theorem partSoloCell1100k28_28_1 : entry policySoloCell1100k28 28 28 236501 134406 2 1 = true := by decide +kernel

private theorem partSoloCell1100k28_28_2 : entry policySoloCell1100k28 28 28 134406 101653 3 1 = true := by decide +kernel

private theorem partSoloCell1100k28_28_3 : entry policySoloCell1100k28 28 28 101653 70069 4 1 = true := by decide +kernel

private theorem partSoloCell1100k28_28_4 : entry policySoloCell1100k28 28 28 70069 54250 5 1 = true := by decide +kernel

private theorem partSoloCell1100k28_28_5 : entry policySoloCell1100k28 28 28 54250 47207 5 1 = true := by decide +kernel

private theorem partSoloCell1100k28_28_6 : entry policySoloCell1100k28 28 28 47207 44104 5 1 = true := by decide +kernel

private theorem partSoloCell1100k28_28_7 : entry policySoloCell1100k28 28 28 44104 41738 6 1 = true := by decide +kernel

private theorem partSoloCell1100k28_28_8 : entry policySoloCell1100k28 28 28 41738 40329 5 0 = true := by decide +kernel

private theorem partSoloCell1100k28_28_9 : entry policySoloCell1100k28 28 28 40329 38525 5 0 = true := by decide +kernel

private theorem partSoloCell1100k28_28_10 : entry policySoloCell1100k28 28 28 38525 35980 5 0 = true := by decide +kernel

private theorem partSoloCell1100k28_28_11 : entry policySoloCell1100k28 28 28 35980 32622 5 0 = true := by decide +kernel

private theorem partSoloCell1100k28_28_12 : entry policySoloCell1100k28 28 28 32622 27682 5 0 = true := by decide +kernel

private theorem partSoloCell1100k28_28_13 : entry policySoloCell1100k28 28 28 27682 19932 5 0 = true := by decide +kernel

private theorem partSoloCell1100k28_28_14 : entry policySoloCell1100k28 28 28 19932 9271 4 0 = true := by decide +kernel

private theorem partSoloCell1100k28_28_15 : entry policySoloCell1100k28 28 28 9271 1309 2 0 = true := by decide +kernel

private theorem partSoloCell1100k28_28_16 : entry policySoloCell1100k28 28 28 1309 0 1 1 = true := by decide +kernel

theorem cSoloCell1100k28_28 : Covers policySoloCell1100k28 28 28 :=
  ChainAt.cons partSoloCell1100k28_28_0 (ChainAt.cons partSoloCell1100k28_28_1 (ChainAt.cons partSoloCell1100k28_28_2 (ChainAt.cons partSoloCell1100k28_28_3 (ChainAt.cons partSoloCell1100k28_28_4 (ChainAt.cons partSoloCell1100k28_28_5 (ChainAt.cons partSoloCell1100k28_28_6 (ChainAt.cons partSoloCell1100k28_28_7 (ChainAt.cons partSoloCell1100k28_28_8 (ChainAt.cons partSoloCell1100k28_28_9 (ChainAt.cons partSoloCell1100k28_28_10 (ChainAt.cons partSoloCell1100k28_28_11 (ChainAt.cons partSoloCell1100k28_28_12 (ChainAt.cons partSoloCell1100k28_28_13 (ChainAt.cons partSoloCell1100k28_28_14 (ChainAt.cons partSoloCell1100k28_28_15 (ChainAt.endAt partSoloCell1100k28_28_16))))))))))))))))

theorem tableSoloCell1100k28 : Table policySoloCell1100k28 28 28 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSoloCell1100k28_28⟩

end Conjectures.Erdos272.ShortBound.Ascent
