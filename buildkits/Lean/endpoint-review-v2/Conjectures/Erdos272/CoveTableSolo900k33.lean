module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 900 through 999 with witness sizes from 33 to 36. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySolo900k33 : Mid.Policy := ⟨900, 999, 8, 5, 10483, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSolo900k33_33_0 : entry policySolo900k33 33 36 254000 182759 3 1 = true := by decide +kernel

private theorem partSolo900k33_33_1 : entry policySolo900k33 33 36 182759 143181 5 1 = true := by decide +kernel

private theorem partSolo900k33_33_2 : entry policySolo900k33 33 36 143181 133756 6 0 = true := by decide +kernel

private theorem partSolo900k33_33_3 : entry policySolo900k33 33 36 133756 128223 6 0 = true := by decide +kernel

private theorem partSolo900k33_33_4 : entry policySolo900k33 33 36 128223 124899 6 0 = true := by decide +kernel

private theorem partSolo900k33_33_5 : entry policySolo900k33 33 36 124899 116020 6 0 = true := by decide +kernel

private theorem partSolo900k33_33_6 : entry policySolo900k33 33 36 116020 105979 6 0 = true := by decide +kernel

private theorem partSolo900k33_33_7 : entry policySolo900k33 33 36 105979 93593 5 0 = true := by decide +kernel

private theorem partSolo900k33_33_8 : entry policySolo900k33 33 36 93593 82834 5 0 = true := by decide +kernel

private theorem partSolo900k33_33_9 : entry policySolo900k33 33 36 82834 73587 5 0 = true := by decide +kernel

private theorem partSolo900k33_33_10 : entry policySolo900k33 33 36 73587 65413 5 0 = true := by decide +kernel

private theorem partSolo900k33_33_11 : entry policySolo900k33 33 36 65413 57969 5 0 = true := by decide +kernel

private theorem partSolo900k33_33_12 : entry policySolo900k33 33 36 57969 51008 5 0 = true := by decide +kernel

private theorem partSolo900k33_33_13 : entry policySolo900k33 33 36 51008 43942 5 0 = true := by decide +kernel

private theorem partSolo900k33_33_14 : entry policySolo900k33 33 36 43942 36736 5 0 = true := by decide +kernel

private theorem partSolo900k33_33_15 : entry policySolo900k33 33 36 36736 28736 5 0 = true := by decide +kernel

private theorem partSolo900k33_33_16 : entry policySolo900k33 33 36 28736 21818 4 0 = true := by decide +kernel

private theorem partSolo900k33_33_17 : entry policySolo900k33 33 36 21818 11698 4 0 = true := by decide +kernel

private theorem partSolo900k33_33_18 : entry policySolo900k33 33 36 11698 0 3 0 = true := by decide +kernel

theorem cSolo900k33_33 : Covers policySolo900k33 33 36 :=
  ChainAt.cons partSolo900k33_33_0 (ChainAt.cons partSolo900k33_33_1 (ChainAt.cons partSolo900k33_33_2 (ChainAt.cons partSolo900k33_33_3 (ChainAt.cons partSolo900k33_33_4 (ChainAt.cons partSolo900k33_33_5 (ChainAt.cons partSolo900k33_33_6 (ChainAt.cons partSolo900k33_33_7 (ChainAt.cons partSolo900k33_33_8 (ChainAt.cons partSolo900k33_33_9 (ChainAt.cons partSolo900k33_33_10 (ChainAt.cons partSolo900k33_33_11 (ChainAt.cons partSolo900k33_33_12 (ChainAt.cons partSolo900k33_33_13 (ChainAt.cons partSolo900k33_33_14 (ChainAt.cons partSolo900k33_33_15 (ChainAt.cons partSolo900k33_33_16 (ChainAt.cons partSolo900k33_33_17 (ChainAt.endAt partSolo900k33_33_18))))))))))))))))))

theorem tableSolo900k33 : Table policySolo900k33 33 36 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSolo900k33_33⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
