module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 900 through 979 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySolo900k27 : Mid.Policy := ⟨900, 979, 8, 5, 9193, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSolo900k27_27_0 : entry policySolo900k27 27 27 254000 196500 1 1 = true := by decide +kernel

private theorem partSolo900k27_27_1 : entry policySolo900k27 27 27 196500 120555 2 1 = true := by decide +kernel

private theorem partSolo900k27_27_2 : entry policySolo900k27 27 27 120555 88642 3 1 = true := by decide +kernel

private theorem partSolo900k27_27_3 : entry policySolo900k27 27 27 88642 68946 3 998 = true := by decide +kernel

private theorem partSolo900k27_27_4 : entry policySolo900k27 27 27 68946 52434 4 998 = true := by decide +kernel

private theorem partSolo900k27_27_5 : entry policySolo900k27 27 27 52434 42453 5 998 = true := by decide +kernel

private theorem partSolo900k27_27_6 : entry policySolo900k27 27 27 42453 37581 5 998 = true := by decide +kernel

private theorem partSolo900k27_27_7 : entry policySolo900k27 27 27 37581 34039 6 998 = true := by decide +kernel

private theorem partSolo900k27_27_8 : entry policySolo900k27 27 27 34039 31607 6 998 = true := by decide +kernel

private theorem partSolo900k27_27_9 : entry policySolo900k27 27 27 31607 28780 5 0 = true := by decide +kernel

private theorem partSolo900k27_27_10 : entry policySolo900k27 27 27 28780 24634 5 0 = true := by decide +kernel

private theorem partSolo900k27_27_11 : entry policySolo900k27 27 27 24634 20015 4 0 = true := by decide +kernel

private theorem partSolo900k27_27_12 : entry policySolo900k27 27 27 20015 12220 4 0 = true := by decide +kernel

private theorem partSolo900k27_27_13 : entry policySolo900k27 27 27 12220 1313 3 0 = true := by decide +kernel

private theorem partSolo900k27_27_14 : entry policySolo900k27 27 27 1313 0 1 1 = true := by decide +kernel

theorem cSolo900k27_27 : Covers policySolo900k27 27 27 :=
  ChainAt.cons partSolo900k27_27_0 (ChainAt.cons partSolo900k27_27_1 (ChainAt.cons partSolo900k27_27_2 (ChainAt.cons partSolo900k27_27_3 (ChainAt.cons partSolo900k27_27_4 (ChainAt.cons partSolo900k27_27_5 (ChainAt.cons partSolo900k27_27_6 (ChainAt.cons partSolo900k27_27_7 (ChainAt.cons partSolo900k27_27_8 (ChainAt.cons partSolo900k27_27_9 (ChainAt.cons partSolo900k27_27_10 (ChainAt.cons partSolo900k27_27_11 (ChainAt.cons partSolo900k27_27_12 (ChainAt.cons partSolo900k27_27_13 (ChainAt.endAt partSolo900k27_27_14))))))))))))))

theorem tableSolo900k27 : Table policySolo900k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSolo900k27_27⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
