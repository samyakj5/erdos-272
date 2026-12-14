module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1151 through 1199 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policySoloCell1151k27 : Mid.Policy := ⟨1151, 1199, 7, 5, 9739, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSoloCell1151k27_27_0 : entry policySoloCell1151k27 27 27 254000 221453 1 1 = true := by decide +kernel

private theorem partSoloCell1151k27_27_1 : entry policySoloCell1151k27 27 27 221453 125190 2 1 = true := by decide +kernel

private theorem partSoloCell1151k27_27_2 : entry policySoloCell1151k27 27 27 125190 93540 3 1 = true := by decide +kernel

private theorem partSoloCell1151k27_27_3 : entry policySoloCell1151k27 27 27 93540 63444 4 1 = true := by decide +kernel

private theorem partSoloCell1151k27_27_4 : entry policySoloCell1151k27 27 27 63444 48284 5 1 = true := by decide +kernel

private theorem partSoloCell1151k27_27_5 : entry policySoloCell1151k27 27 27 48284 41117 5 1 = true := by decide +kernel

private theorem partSoloCell1151k27_27_6 : entry policySoloCell1151k27 27 27 41117 37699 5 1 = true := by decide +kernel

private theorem partSoloCell1151k27_27_7 : entry policySoloCell1151k27 27 27 37699 35790 5 1 = true := by decide +kernel

private theorem partSoloCell1151k27_27_8 : entry policySoloCell1151k27 27 27 35790 34031 6 1 = true := by decide +kernel

private theorem partSoloCell1151k27_27_9 : entry policySoloCell1151k27 27 27 34031 32388 5 0 = true := by decide +kernel

private theorem partSoloCell1151k27_27_10 : entry policySoloCell1151k27 27 27 32388 30048 5 0 = true := by decide +kernel

private theorem partSoloCell1151k27_27_11 : entry policySoloCell1151k27 27 27 30048 26190 5 0 = true := by decide +kernel

private theorem partSoloCell1151k27_27_12 : entry policySoloCell1151k27 27 27 26190 19851 5 0 = true := by decide +kernel

private theorem partSoloCell1151k27_27_13 : entry policySoloCell1151k27 27 27 19851 10493 4 0 = true := by decide +kernel

private theorem partSoloCell1151k27_27_14 : entry policySoloCell1151k27 27 27 10493 0 3 0 = true := by decide +kernel

theorem cSoloCell1151k27_27 : Covers policySoloCell1151k27 27 27 :=
  ChainAt.cons partSoloCell1151k27_27_0 (ChainAt.cons partSoloCell1151k27_27_1 (ChainAt.cons partSoloCell1151k27_27_2 (ChainAt.cons partSoloCell1151k27_27_3 (ChainAt.cons partSoloCell1151k27_27_4 (ChainAt.cons partSoloCell1151k27_27_5 (ChainAt.cons partSoloCell1151k27_27_6 (ChainAt.cons partSoloCell1151k27_27_7 (ChainAt.cons partSoloCell1151k27_27_8 (ChainAt.cons partSoloCell1151k27_27_9 (ChainAt.cons partSoloCell1151k27_27_10 (ChainAt.cons partSoloCell1151k27_27_11 (ChainAt.cons partSoloCell1151k27_27_12 (ChainAt.cons partSoloCell1151k27_27_13 (ChainAt.endAt partSoloCell1151k27_27_14))))))))))))))

theorem tableSoloCell1151k27 : Table policySoloCell1151k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSoloCell1151k27_27⟩

end Conjectures.Erdos272.ShortBound.Ascent
