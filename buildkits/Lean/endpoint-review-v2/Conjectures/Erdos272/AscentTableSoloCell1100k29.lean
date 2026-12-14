module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1150 with witness sizes from 29 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policySoloCell1100k29 : Mid.Policy := ⟨1100, 1150, 7, 5, 10343, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSoloCell1100k29_29_0 : entry policySoloCell1100k29 29 29 254000 150509 2 1 = true := by decide +kernel

private theorem partSoloCell1100k29_29_1 : entry policySoloCell1100k29 29 29 150509 113656 3 1 = true := by decide +kernel

private theorem partSoloCell1100k29_29_2 : entry policySoloCell1100k29 29 29 113656 86115 4 1 = true := by decide +kernel

private theorem partSoloCell1100k29_29_3 : entry policySoloCell1100k29 29 29 86115 65886 5 1 = true := by decide +kernel

private theorem partSoloCell1100k29_29_4 : entry policySoloCell1100k29 29 29 65886 58062 5 1 = true := by decide +kernel

private theorem partSoloCell1100k29_29_5 : entry policySoloCell1100k29 29 29 58062 53081 6 1 = true := by decide +kernel

private theorem partSoloCell1100k29_29_6 : entry policySoloCell1100k29 29 29 53081 51156 5 0 = true := by decide +kernel

private theorem partSoloCell1100k29_29_7 : entry policySoloCell1100k29 29 29 51156 48850 5 0 = true := by decide +kernel

private theorem partSoloCell1100k29_29_8 : entry policySoloCell1100k29 29 29 48850 46027 5 0 = true := by decide +kernel

private theorem partSoloCell1100k29_29_9 : entry policySoloCell1100k29 29 29 46027 42634 5 0 = true := by decide +kernel

private theorem partSoloCell1100k29_29_10 : entry policySoloCell1100k29 29 29 42634 38220 5 0 = true := by decide +kernel

private theorem partSoloCell1100k29_29_11 : entry policySoloCell1100k29 29 29 38220 32518 5 0 = true := by decide +kernel

private theorem partSoloCell1100k29_29_12 : entry policySoloCell1100k29 29 29 32518 24505 5 0 = true := by decide +kernel

private theorem partSoloCell1100k29_29_13 : entry policySoloCell1100k29 29 29 24505 14737 4 0 = true := by decide +kernel

private theorem partSoloCell1100k29_29_14 : entry policySoloCell1100k29 29 29 14737 2472 3 0 = true := by decide +kernel

private theorem partSoloCell1100k29_29_15 : entry policySoloCell1100k29 29 29 2472 0 1 1 = true := by decide +kernel

theorem cSoloCell1100k29_29 : Covers policySoloCell1100k29 29 29 :=
  ChainAt.cons partSoloCell1100k29_29_0 (ChainAt.cons partSoloCell1100k29_29_1 (ChainAt.cons partSoloCell1100k29_29_2 (ChainAt.cons partSoloCell1100k29_29_3 (ChainAt.cons partSoloCell1100k29_29_4 (ChainAt.cons partSoloCell1100k29_29_5 (ChainAt.cons partSoloCell1100k29_29_6 (ChainAt.cons partSoloCell1100k29_29_7 (ChainAt.cons partSoloCell1100k29_29_8 (ChainAt.cons partSoloCell1100k29_29_9 (ChainAt.cons partSoloCell1100k29_29_10 (ChainAt.cons partSoloCell1100k29_29_11 (ChainAt.cons partSoloCell1100k29_29_12 (ChainAt.cons partSoloCell1100k29_29_13 (ChainAt.cons partSoloCell1100k29_29_14 (ChainAt.endAt partSoloCell1100k29_29_15)))))))))))))))

private theorem partSoloCell1100k29_30_0 : entry policySoloCell1100k29 30 30 254000 166151 2 1 = true := by decide +kernel

private theorem partSoloCell1100k29_30_1 : entry policySoloCell1100k29 30 30 166151 123268 3 1 = true := by decide +kernel

private theorem partSoloCell1100k29_30_2 : entry policySoloCell1100k29 30 30 123268 96522 4 1 = true := by decide +kernel

private theorem partSoloCell1100k29_30_3 : entry policySoloCell1100k29 30 30 96522 76005 5 1 = true := by decide +kernel

private theorem partSoloCell1100k29_30_4 : entry policySoloCell1100k29 30 30 76005 66122 6 1 = true := by decide +kernel

private theorem partSoloCell1100k29_30_5 : entry policySoloCell1100k29 30 30 66122 60956 6 0 = true := by decide +kernel

private theorem partSoloCell1100k29_30_6 : entry policySoloCell1100k29 30 30 60956 56600 5 0 = true := by decide +kernel

private theorem partSoloCell1100k29_30_7 : entry policySoloCell1100k29 30 30 56600 51731 5 0 = true := by decide +kernel

private theorem partSoloCell1100k29_30_8 : entry policySoloCell1100k29 30 30 51731 46117 5 0 = true := by decide +kernel

private theorem partSoloCell1100k29_30_9 : entry policySoloCell1100k29 30 30 46117 39440 5 0 = true := by decide +kernel

private theorem partSoloCell1100k29_30_10 : entry policySoloCell1100k29 30 30 39440 31096 5 0 = true := by decide +kernel

private theorem partSoloCell1100k29_30_11 : entry policySoloCell1100k29 30 30 31096 22978 4 0 = true := by decide +kernel

private theorem partSoloCell1100k29_30_12 : entry policySoloCell1100k29 30 30 22978 10612 4 0 = true := by decide +kernel

private theorem partSoloCell1100k29_30_13 : entry policySoloCell1100k29 30 30 10612 2716 2 0 = true := by decide +kernel

private theorem partSoloCell1100k29_30_14 : entry policySoloCell1100k29 30 30 2716 0 1 1 = true := by decide +kernel

theorem cSoloCell1100k29_30 : Covers policySoloCell1100k29 30 30 :=
  ChainAt.cons partSoloCell1100k29_30_0 (ChainAt.cons partSoloCell1100k29_30_1 (ChainAt.cons partSoloCell1100k29_30_2 (ChainAt.cons partSoloCell1100k29_30_3 (ChainAt.cons partSoloCell1100k29_30_4 (ChainAt.cons partSoloCell1100k29_30_5 (ChainAt.cons partSoloCell1100k29_30_6 (ChainAt.cons partSoloCell1100k29_30_7 (ChainAt.cons partSoloCell1100k29_30_8 (ChainAt.cons partSoloCell1100k29_30_9 (ChainAt.cons partSoloCell1100k29_30_10 (ChainAt.cons partSoloCell1100k29_30_11 (ChainAt.cons partSoloCell1100k29_30_12 (ChainAt.cons partSoloCell1100k29_30_13 (ChainAt.endAt partSoloCell1100k29_30_14))))))))))))))

theorem tableSoloCell1100k29 : Table policySoloCell1100k29 29 30 := by
  intro h hh hm
  by_cases h29 : h ≤ 29
  · exact ⟨_,_,by omega,h29,cSoloCell1100k29_29⟩
  exact ⟨_,_,by omega,by omega,cSoloCell1100k29_30⟩

end Conjectures.Erdos272.ShortBound.Ascent
