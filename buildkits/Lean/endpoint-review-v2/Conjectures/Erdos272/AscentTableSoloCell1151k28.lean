module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1151 through 1199 with witness sizes from 28 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policySoloCell1151k28 : Mid.Policy := ⟨1151, 1199, 7, 5, 9739, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSoloCell1151k28_28_0 : entry policySoloCell1151k28 28 28 254000 222322 1 1 = true := by decide +kernel

private theorem partSoloCell1151k28_28_1 : entry policySoloCell1151k28 28 28 222322 124505 2 1 = true := by decide +kernel

private theorem partSoloCell1151k28_28_2 : entry policySoloCell1151k28 28 28 124505 86711 3 1 = true := by decide +kernel

private theorem partSoloCell1151k28_28_3 : entry policySoloCell1151k28 28 28 86711 59890 4 1 = true := by decide +kernel

private theorem partSoloCell1151k28_28_4 : entry policySoloCell1151k28 28 28 59890 45237 5 1 = true := by decide +kernel

private theorem partSoloCell1151k28_28_5 : entry policySoloCell1151k28 28 28 45237 38564 5 1 = true := by decide +kernel

private theorem partSoloCell1151k28_28_6 : entry policySoloCell1151k28 28 28 38564 34203 6 1 = true := by decide +kernel

private theorem partSoloCell1151k28_28_7 : entry policySoloCell1151k28 28 28 34203 29345 5 0 = true := by decide +kernel

private theorem partSoloCell1151k28_28_8 : entry policySoloCell1151k28 28 28 29345 21931 5 0 = true := by decide +kernel

private theorem partSoloCell1151k28_28_9 : entry policySoloCell1151k28 28 28 21931 11790 4 0 = true := by decide +kernel

private theorem partSoloCell1151k28_28_10 : entry policySoloCell1151k28 28 28 11790 0 3 0 = true := by decide +kernel

theorem cSoloCell1151k28_28 : Covers policySoloCell1151k28 28 28 :=
  ChainAt.cons partSoloCell1151k28_28_0 (ChainAt.cons partSoloCell1151k28_28_1 (ChainAt.cons partSoloCell1151k28_28_2 (ChainAt.cons partSoloCell1151k28_28_3 (ChainAt.cons partSoloCell1151k28_28_4 (ChainAt.cons partSoloCell1151k28_28_5 (ChainAt.cons partSoloCell1151k28_28_6 (ChainAt.cons partSoloCell1151k28_28_7 (ChainAt.cons partSoloCell1151k28_28_8 (ChainAt.cons partSoloCell1151k28_28_9 (ChainAt.endAt partSoloCell1151k28_28_10))))))))))

theorem tableSoloCell1151k28 : Table policySoloCell1151k28 28 28 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSoloCell1151k28_28⟩

end Conjectures.Erdos272.ShortBound.Ascent
