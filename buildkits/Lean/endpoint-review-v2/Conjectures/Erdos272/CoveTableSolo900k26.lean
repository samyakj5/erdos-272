module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 900 through 955 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySolo900k26 : Mid.Policy := ⟨900, 955, 8, 5, 8896, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSolo900k26_26_0 : entry policySolo900k26 26 26 254000 195389 1 1 = true := by decide +kernel

private theorem partSolo900k26_26_1 : entry policySolo900k26 26 26 195389 121849 2 1 = true := by decide +kernel

private theorem partSolo900k26_26_2 : entry policySolo900k26 26 26 121849 90341 3 1 = true := by decide +kernel

private theorem partSolo900k26_26_3 : entry policySolo900k26 26 26 90341 68879 3 998 = true := by decide +kernel

private theorem partSolo900k26_26_4 : entry policySolo900k26 26 26 68879 52070 4 998 = true := by decide +kernel

private theorem partSolo900k26_26_5 : entry policySolo900k26 26 26 52070 42236 5 998 = true := by decide +kernel

private theorem partSolo900k26_26_6 : entry policySolo900k26 26 26 42236 37196 5 998 = true := by decide +kernel

private theorem partSolo900k26_26_7 : entry policySolo900k26 26 26 37196 34295 5 998 = true := by decide +kernel

private theorem partSolo900k26_26_8 : entry policySolo900k26 26 26 34295 31836 6 998 = true := by decide +kernel

private theorem partSolo900k26_26_9 : entry policySolo900k26 26 26 31836 30103 6 998 = true := by decide +kernel

private theorem partSolo900k26_26_10 : entry policySolo900k26 26 26 30103 27841 5 0 = true := by decide +kernel

private theorem partSolo900k26_26_11 : entry policySolo900k26 26 26 27841 24345 5 0 = true := by decide +kernel

private theorem partSolo900k26_26_12 : entry policySolo900k26 26 26 24345 20364 4 0 = true := by decide +kernel

private theorem partSolo900k26_26_13 : entry policySolo900k26 26 26 20364 13394 4 0 = true := by decide +kernel

private theorem partSolo900k26_26_14 : entry policySolo900k26 26 26 13394 4106 3 0 = true := by decide +kernel

private theorem partSolo900k26_26_15 : entry policySolo900k26 26 26 4106 0 2 0 = true := by decide +kernel

theorem cSolo900k26_26 : Covers policySolo900k26 26 26 :=
  ChainAt.cons partSolo900k26_26_0 (ChainAt.cons partSolo900k26_26_1 (ChainAt.cons partSolo900k26_26_2 (ChainAt.cons partSolo900k26_26_3 (ChainAt.cons partSolo900k26_26_4 (ChainAt.cons partSolo900k26_26_5 (ChainAt.cons partSolo900k26_26_6 (ChainAt.cons partSolo900k26_26_7 (ChainAt.cons partSolo900k26_26_8 (ChainAt.cons partSolo900k26_26_9 (ChainAt.cons partSolo900k26_26_10 (ChainAt.cons partSolo900k26_26_11 (ChainAt.cons partSolo900k26_26_12 (ChainAt.cons partSolo900k26_26_13 (ChainAt.cons partSolo900k26_26_14 (ChainAt.endAt partSolo900k26_26_15)))))))))))))))

theorem tableSolo900k26 : Table policySolo900k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSolo900k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
