module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1139 through 1199 with witness sizes from 25 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policySoloCell1139k25 : Mid.Policy := ⟨1139, 1199, 7, 5, 9665, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSoloCell1139k25_25_0 : entry policySoloCell1139k25 25 25 254000 163209 1 1 = true := by decide +kernel

private theorem partSoloCell1139k25_25_1 : entry policySoloCell1139k25 25 25 163209 96861 2 1 = true := by decide +kernel

private theorem partSoloCell1139k25_25_2 : entry policySoloCell1139k25 25 25 96861 59905 3 1 = true := by decide +kernel

private theorem partSoloCell1139k25_25_3 : entry policySoloCell1139k25 25 25 59905 39810 4 1 = true := by decide +kernel

private theorem partSoloCell1139k25_25_4 : entry policySoloCell1139k25 25 25 39810 30643 4 1 = true := by decide +kernel

private theorem partSoloCell1139k25_25_5 : entry policySoloCell1139k25 25 25 30643 22821 5 1 = true := by decide +kernel

private theorem partSoloCell1139k25_25_6 : entry policySoloCell1139k25 25 25 22821 17306 5 1 = true := by decide +kernel

private theorem partSoloCell1139k25_25_7 : entry policySoloCell1139k25 25 25 17306 11052 4 0 = true := by decide +kernel

private theorem partSoloCell1139k25_25_8 : entry policySoloCell1139k25 25 25 11052 473 3 0 = true := by decide +kernel

private theorem partSoloCell1139k25_25_9 : entry policySoloCell1139k25 25 25 473 0 1 1 = true := by decide +kernel

theorem cSoloCell1139k25_25 : Covers policySoloCell1139k25 25 25 :=
  ChainAt.cons partSoloCell1139k25_25_0 (ChainAt.cons partSoloCell1139k25_25_1 (ChainAt.cons partSoloCell1139k25_25_2 (ChainAt.cons partSoloCell1139k25_25_3 (ChainAt.cons partSoloCell1139k25_25_4 (ChainAt.cons partSoloCell1139k25_25_5 (ChainAt.cons partSoloCell1139k25_25_6 (ChainAt.cons partSoloCell1139k25_25_7 (ChainAt.cons partSoloCell1139k25_25_8 (ChainAt.endAt partSoloCell1139k25_25_9)))))))))

private theorem partSoloCell1139k25_26_0 : entry policySoloCell1139k25 26 26 254000 193060 1 1 = true := by decide +kernel

private theorem partSoloCell1139k25_26_1 : entry policySoloCell1139k25 26 26 193060 113073 2 1 = true := by decide +kernel

private theorem partSoloCell1139k25_26_2 : entry policySoloCell1139k25 26 26 113073 75886 3 1 = true := by decide +kernel

private theorem partSoloCell1139k25_26_3 : entry policySoloCell1139k25 26 26 75886 52420 4 1 = true := by decide +kernel

private theorem partSoloCell1139k25_26_4 : entry policySoloCell1139k25 26 26 52420 42883 4 1 = true := by decide +kernel

private theorem partSoloCell1139k25_26_5 : entry policySoloCell1139k25 26 26 42883 34854 5 1 = true := by decide +kernel

private theorem partSoloCell1139k25_26_6 : entry policySoloCell1139k25 26 26 34854 30327 5 1 = true := by decide +kernel

private theorem partSoloCell1139k25_26_7 : entry policySoloCell1139k25 26 26 30327 27505 5 1 = true := by decide +kernel

private theorem partSoloCell1139k25_26_8 : entry policySoloCell1139k25 26 26 27505 25382 5 1 = true := by decide +kernel

private theorem partSoloCell1139k25_26_9 : entry policySoloCell1139k25 26 26 25382 22144 5 0 = true := by decide +kernel

private theorem partSoloCell1139k25_26_10 : entry policySoloCell1139k25 26 26 22144 16225 5 0 = true := by decide +kernel

private theorem partSoloCell1139k25_26_11 : entry policySoloCell1139k25 26 26 16225 5951 4 0 = true := by decide +kernel

private theorem partSoloCell1139k25_26_12 : entry policySoloCell1139k25 26 26 5951 0 2 0 = true := by decide +kernel

theorem cSoloCell1139k25_26 : Covers policySoloCell1139k25 26 26 :=
  ChainAt.cons partSoloCell1139k25_26_0 (ChainAt.cons partSoloCell1139k25_26_1 (ChainAt.cons partSoloCell1139k25_26_2 (ChainAt.cons partSoloCell1139k25_26_3 (ChainAt.cons partSoloCell1139k25_26_4 (ChainAt.cons partSoloCell1139k25_26_5 (ChainAt.cons partSoloCell1139k25_26_6 (ChainAt.cons partSoloCell1139k25_26_7 (ChainAt.cons partSoloCell1139k25_26_8 (ChainAt.cons partSoloCell1139k25_26_9 (ChainAt.cons partSoloCell1139k25_26_10 (ChainAt.cons partSoloCell1139k25_26_11 (ChainAt.endAt partSoloCell1139k25_26_12))))))))))))

theorem tableSoloCell1139k25 : Table policySoloCell1139k25 25 26 := by
  intro h hh hm
  by_cases h25 : h ≤ 25
  · exact ⟨_,_,by omega,h25,cSoloCell1139k25_25⟩
  exact ⟨_,_,by omega,by omega,cSoloCell1139k25_26⟩

end Conjectures.Erdos272.ShortBound.Ascent
