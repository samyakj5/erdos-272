module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1151 through 1199 with witness sizes from 29 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policySoloCell1151k29 : Mid.Policy := ⟨1151, 1199, 7, 5, 9923, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSoloCell1151k29_29_0 : entry policySoloCell1151k29 29 30 254000 159881 2 1 = true := by decide +kernel

private theorem partSoloCell1151k29_29_1 : entry policySoloCell1151k29 29 30 159881 117439 3 1 = true := by decide +kernel

private theorem partSoloCell1151k29_29_2 : entry policySoloCell1151k29 29 30 117439 89341 4 1 = true := by decide +kernel

private theorem partSoloCell1151k29_29_3 : entry policySoloCell1151k29 29 30 89341 70351 5 1 = true := by decide +kernel

private theorem partSoloCell1151k29_29_4 : entry policySoloCell1151k29 29 30 70351 63199 5 1 = true := by decide +kernel

private theorem partSoloCell1151k29_29_5 : entry policySoloCell1151k29 29 30 63199 58166 6 1 = true := by decide +kernel

private theorem partSoloCell1151k29_29_6 : entry policySoloCell1151k29 29 30 58166 55717 6 1 = true := by decide +kernel

private theorem partSoloCell1151k29_29_7 : entry policySoloCell1151k29 29 30 55717 53742 6 0 = true := by decide +kernel

private theorem partSoloCell1151k29_29_8 : entry policySoloCell1151k29 29 30 53742 51509 6 0 = true := by decide +kernel

private theorem partSoloCell1151k29_29_9 : entry policySoloCell1151k29 29 30 51509 49571 5 0 = true := by decide +kernel

private theorem partSoloCell1151k29_29_10 : entry policySoloCell1151k29 29 30 49571 47162 5 0 = true := by decide +kernel

private theorem partSoloCell1151k29_29_11 : entry policySoloCell1151k29 29 30 47162 44179 5 0 = true := by decide +kernel

private theorem partSoloCell1151k29_29_12 : entry policySoloCell1151k29 29 30 44179 40577 5 0 = true := by decide +kernel

private theorem partSoloCell1151k29_29_13 : entry policySoloCell1151k29 29 30 40577 35898 5 0 = true := by decide +kernel

private theorem partSoloCell1151k29_29_14 : entry policySoloCell1151k29 29 30 35898 29468 5 0 = true := by decide +kernel

private theorem partSoloCell1151k29_29_15 : entry policySoloCell1151k29 29 30 29468 20658 5 0 = true := by decide +kernel

private theorem partSoloCell1151k29_29_16 : entry policySoloCell1151k29 29 30 20658 8802 4 0 = true := by decide +kernel

private theorem partSoloCell1151k29_29_17 : entry policySoloCell1151k29 29 30 8802 0 2 0 = true := by decide +kernel

theorem cSoloCell1151k29_29 : Covers policySoloCell1151k29 29 30 :=
  ChainAt.cons partSoloCell1151k29_29_0 (ChainAt.cons partSoloCell1151k29_29_1 (ChainAt.cons partSoloCell1151k29_29_2 (ChainAt.cons partSoloCell1151k29_29_3 (ChainAt.cons partSoloCell1151k29_29_4 (ChainAt.cons partSoloCell1151k29_29_5 (ChainAt.cons partSoloCell1151k29_29_6 (ChainAt.cons partSoloCell1151k29_29_7 (ChainAt.cons partSoloCell1151k29_29_8 (ChainAt.cons partSoloCell1151k29_29_9 (ChainAt.cons partSoloCell1151k29_29_10 (ChainAt.cons partSoloCell1151k29_29_11 (ChainAt.cons partSoloCell1151k29_29_12 (ChainAt.cons partSoloCell1151k29_29_13 (ChainAt.cons partSoloCell1151k29_29_14 (ChainAt.cons partSoloCell1151k29_29_15 (ChainAt.cons partSoloCell1151k29_29_16 (ChainAt.endAt partSoloCell1151k29_29_17)))))))))))))))))

theorem tableSoloCell1151k29 : Table policySoloCell1151k29 29 30 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSoloCell1151k29_29⟩

end Conjectures.Erdos272.ShortBound.Ascent
