module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1116 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policySoloCell1100k27 : Mid.Policy := ⟨1100, 1116, 7, 5, 10037, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSoloCell1100k27_27_0 : entry policySoloCell1100k27 27 27 254000 235592 1 1 = true := by decide +kernel

private theorem partSoloCell1100k27_27_1 : entry policySoloCell1100k27 27 27 235592 135153 2 1 = true := by decide +kernel

private theorem partSoloCell1100k27_27_2 : entry policySoloCell1100k27 27 27 135153 103350 3 1 = true := by decide +kernel

private theorem partSoloCell1100k27_27_3 : entry policySoloCell1100k27 27 27 103350 70440 4 1 = true := by decide +kernel

private theorem partSoloCell1100k27_27_4 : entry policySoloCell1100k27 27 27 70440 54353 5 1 = true := by decide +kernel

private theorem partSoloCell1100k27_27_5 : entry policySoloCell1100k27 27 27 54353 47305 5 1 = true := by decide +kernel

private theorem partSoloCell1100k27_27_6 : entry policySoloCell1100k27 27 27 47305 44092 5 1 = true := by decide +kernel

private theorem partSoloCell1100k27_27_7 : entry policySoloCell1100k27 27 27 44092 42048 6 1 = true := by decide +kernel

private theorem partSoloCell1100k27_27_8 : entry policySoloCell1100k27 27 27 42048 40950 6 1 = true := by decide +kernel

private theorem partSoloCell1100k27_27_9 : entry policySoloCell1100k27 27 27 40950 40063 6 1 = true := by decide +kernel

private theorem partSoloCell1100k27_27_10 : entry policySoloCell1100k27 27 27 40063 39650 5 0 = true := by decide +kernel

private theorem partSoloCell1100k27_27_11 : entry policySoloCell1100k27 27 27 39650 39104 5 0 = true := by decide +kernel

private theorem partSoloCell1100k27_27_12 : entry policySoloCell1100k27 27 27 39104 38374 5 0 = true := by decide +kernel

private theorem partSoloCell1100k27_27_13 : entry policySoloCell1100k27 27 27 38374 37179 5 0 = true := by decide +kernel

private theorem partSoloCell1100k27_27_14 : entry policySoloCell1100k27 27 27 37179 35578 5 0 = true := by decide +kernel

private theorem partSoloCell1100k27_27_15 : entry policySoloCell1100k27 27 27 35578 33424 5 0 = true := by decide +kernel

private theorem partSoloCell1100k27_27_16 : entry policySoloCell1100k27 27 27 33424 30027 5 0 = true := by decide +kernel

private theorem partSoloCell1100k27_27_17 : entry policySoloCell1100k27 27 27 30027 25024 5 0 = true := by decide +kernel

private theorem partSoloCell1100k27_27_18 : entry policySoloCell1100k27 27 27 25024 18897 4 0 = true := by decide +kernel

private theorem partSoloCell1100k27_27_19 : entry policySoloCell1100k27 27 27 18897 7808 4 0 = true := by decide +kernel

private theorem partSoloCell1100k27_27_20 : entry policySoloCell1100k27 27 27 7808 0 2 0 = true := by decide +kernel

theorem cSoloCell1100k27_27 : Covers policySoloCell1100k27 27 27 :=
  ChainAt.cons partSoloCell1100k27_27_0 (ChainAt.cons partSoloCell1100k27_27_1 (ChainAt.cons partSoloCell1100k27_27_2 (ChainAt.cons partSoloCell1100k27_27_3 (ChainAt.cons partSoloCell1100k27_27_4 (ChainAt.cons partSoloCell1100k27_27_5 (ChainAt.cons partSoloCell1100k27_27_6 (ChainAt.cons partSoloCell1100k27_27_7 (ChainAt.cons partSoloCell1100k27_27_8 (ChainAt.cons partSoloCell1100k27_27_9 (ChainAt.cons partSoloCell1100k27_27_10 (ChainAt.cons partSoloCell1100k27_27_11 (ChainAt.cons partSoloCell1100k27_27_12 (ChainAt.cons partSoloCell1100k27_27_13 (ChainAt.cons partSoloCell1100k27_27_14 (ChainAt.cons partSoloCell1100k27_27_15 (ChainAt.cons partSoloCell1100k27_27_16 (ChainAt.cons partSoloCell1100k27_27_17 (ChainAt.cons partSoloCell1100k27_27_18 (ChainAt.cons partSoloCell1100k27_27_19 (ChainAt.endAt partSoloCell1100k27_27_20))))))))))))))))))))

theorem tableSoloCell1100k27 : Table policySoloCell1100k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSoloCell1100k27_27⟩

end Conjectures.Erdos272.ShortBound.Ascent
