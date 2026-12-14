module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1138 with witness sizes from 25 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policySoloCell1100k25 : Mid.Policy := ⟨1100, 1138, 7, 5, 9905, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSoloCell1100k25_25_0 : entry policySoloCell1100k25 25 25 254000 171956 1 1 = true := by decide +kernel

private theorem partSoloCell1100k25_25_1 : entry policySoloCell1100k25 25 25 171956 104004 2 1 = true := by decide +kernel

private theorem partSoloCell1100k25_25_2 : entry policySoloCell1100k25 25 25 104004 65143 3 1 = true := by decide +kernel

private theorem partSoloCell1100k25_25_3 : entry policySoloCell1100k25 25 25 65143 44442 4 1 = true := by decide +kernel

private theorem partSoloCell1100k25_25_4 : entry policySoloCell1100k25 25 25 44442 35390 4 1 = true := by decide +kernel

private theorem partSoloCell1100k25_25_5 : entry policySoloCell1100k25 25 25 35390 27959 5 1 = true := by decide +kernel

private theorem partSoloCell1100k25_25_6 : entry policySoloCell1100k25 25 25 27959 23195 5 1 = true := by decide +kernel

private theorem partSoloCell1100k25_25_7 : entry policySoloCell1100k25 25 25 23195 19572 5 1 = true := by decide +kernel

private theorem partSoloCell1100k25_25_8 : entry policySoloCell1100k25 25 25 19572 15086 4 0 = true := by decide +kernel

private theorem partSoloCell1100k25_25_9 : entry policySoloCell1100k25 25 25 15086 5257 4 0 = true := by decide +kernel

private theorem partSoloCell1100k25_25_10 : entry policySoloCell1100k25 25 25 5257 0 2 0 = true := by decide +kernel

theorem cSoloCell1100k25_25 : Covers policySoloCell1100k25 25 25 :=
  ChainAt.cons partSoloCell1100k25_25_0 (ChainAt.cons partSoloCell1100k25_25_1 (ChainAt.cons partSoloCell1100k25_25_2 (ChainAt.cons partSoloCell1100k25_25_3 (ChainAt.cons partSoloCell1100k25_25_4 (ChainAt.cons partSoloCell1100k25_25_5 (ChainAt.cons partSoloCell1100k25_25_6 (ChainAt.cons partSoloCell1100k25_25_7 (ChainAt.cons partSoloCell1100k25_25_8 (ChainAt.cons partSoloCell1100k25_25_9 (ChainAt.endAt partSoloCell1100k25_25_10))))))))))

private theorem partSoloCell1100k25_26_0 : entry policySoloCell1100k25 26 26 254000 202865 1 1 = true := by decide +kernel

private theorem partSoloCell1100k25_26_1 : entry policySoloCell1100k25 26 26 202865 120280 2 1 = true := by decide +kernel

private theorem partSoloCell1100k25_26_2 : entry policySoloCell1100k25 26 26 120280 85896 3 1 = true := by decide +kernel

private theorem partSoloCell1100k25_26_3 : entry policySoloCell1100k25 26 26 85896 58739 4 1 = true := by decide +kernel

private theorem partSoloCell1100k25_26_4 : entry policySoloCell1100k25 26 26 58739 48228 4 1 = true := by decide +kernel

private theorem partSoloCell1100k25_26_5 : entry policySoloCell1100k25 26 26 48228 39824 5 1 = true := by decide +kernel

private theorem partSoloCell1100k25_26_6 : entry policySoloCell1100k25 26 26 39824 35551 5 1 = true := by decide +kernel

private theorem partSoloCell1100k25_26_7 : entry policySoloCell1100k25 26 26 35551 32940 5 1 = true := by decide +kernel

private theorem partSoloCell1100k25_26_8 : entry policySoloCell1100k25 26 26 32940 31679 5 1 = true := by decide +kernel

private theorem partSoloCell1100k25_26_9 : entry policySoloCell1100k25 26 26 31679 30462 5 1 = true := by decide +kernel

private theorem partSoloCell1100k25_26_10 : entry policySoloCell1100k25 26 26 30462 29868 5 1 = true := by decide +kernel

private theorem partSoloCell1100k25_26_11 : entry policySoloCell1100k25 26 26 29868 29179 5 0 = true := by decide +kernel

private theorem partSoloCell1100k25_26_12 : entry policySoloCell1100k25 26 26 29179 28172 5 0 = true := by decide +kernel

private theorem partSoloCell1100k25_26_13 : entry policySoloCell1100k25 26 26 28172 26297 5 0 = true := by decide +kernel

private theorem partSoloCell1100k25_26_14 : entry policySoloCell1100k25 26 26 26297 23081 5 0 = true := by decide +kernel

private theorem partSoloCell1100k25_26_15 : entry policySoloCell1100k25 26 26 23081 17337 5 0 = true := by decide +kernel

private theorem partSoloCell1100k25_26_16 : entry policySoloCell1100k25 26 26 17337 7744 4 0 = true := by decide +kernel

private theorem partSoloCell1100k25_26_17 : entry policySoloCell1100k25 26 26 7744 0 2 0 = true := by decide +kernel

theorem cSoloCell1100k25_26 : Covers policySoloCell1100k25 26 26 :=
  ChainAt.cons partSoloCell1100k25_26_0 (ChainAt.cons partSoloCell1100k25_26_1 (ChainAt.cons partSoloCell1100k25_26_2 (ChainAt.cons partSoloCell1100k25_26_3 (ChainAt.cons partSoloCell1100k25_26_4 (ChainAt.cons partSoloCell1100k25_26_5 (ChainAt.cons partSoloCell1100k25_26_6 (ChainAt.cons partSoloCell1100k25_26_7 (ChainAt.cons partSoloCell1100k25_26_8 (ChainAt.cons partSoloCell1100k25_26_9 (ChainAt.cons partSoloCell1100k25_26_10 (ChainAt.cons partSoloCell1100k25_26_11 (ChainAt.cons partSoloCell1100k25_26_12 (ChainAt.cons partSoloCell1100k25_26_13 (ChainAt.cons partSoloCell1100k25_26_14 (ChainAt.cons partSoloCell1100k25_26_15 (ChainAt.cons partSoloCell1100k25_26_16 (ChainAt.endAt partSoloCell1100k25_26_17)))))))))))))))))

theorem tableSoloCell1100k25 : Table policySoloCell1100k25 25 26 := by
  intro h hh hm
  by_cases h25 : h ≤ 25
  · exact ⟨_,_,by omega,h25,cSoloCell1100k25_25⟩
  exact ⟨_,_,by omega,by omega,cSoloCell1100k25_26⟩

end Conjectures.Erdos272.ShortBound.Ascent
