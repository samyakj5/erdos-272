module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 900 through 979 with witness sizes from 30 to 32. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySolo900k30 : Mid.Policy := ⟨900, 979, 8, 5, 9911, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSolo900k30_30_0 : entry policySolo900k30 30 32 254000 176831 2 1 = true := by decide +kernel

private theorem partSolo900k30_30_1 : entry policySolo900k30 30 32 176831 137168 3 1 = true := by decide +kernel

private theorem partSolo900k30_30_2 : entry policySolo900k30 30 32 137168 119375 4 1 = true := by decide +kernel

private theorem partSolo900k30_30_3 : entry policySolo900k30 30 32 119375 102384 5 1 = true := by decide +kernel

private theorem partSolo900k30_30_4 : entry policySolo900k30 30 32 102384 85349 5 998 = true := by decide +kernel

private theorem partSolo900k30_30_5 : entry policySolo900k30 30 32 85349 77047 6 998 = true := by decide +kernel

private theorem partSolo900k30_30_6 : entry policySolo900k30 30 32 77047 73219 6 0 = true := by decide +kernel

private theorem partSolo900k30_30_7 : entry policySolo900k30 30 32 73219 69776 6 0 = true := by decide +kernel

private theorem partSolo900k30_30_8 : entry policySolo900k30 30 32 69776 66484 6 0 = true := by decide +kernel

private theorem partSolo900k30_30_9 : entry policySolo900k30 30 32 66484 63383 6 0 = true := by decide +kernel

private theorem partSolo900k30_30_10 : entry policySolo900k30 30 32 63383 60387 6 0 = true := by decide +kernel

private theorem partSolo900k30_30_11 : entry policySolo900k30 30 32 60387 58019 5 0 = true := by decide +kernel

private theorem partSolo900k30_30_12 : entry policySolo900k30 30 32 58019 55455 5 0 = true := by decide +kernel

private theorem partSolo900k30_30_13 : entry policySolo900k30 30 32 55455 52901 5 0 = true := by decide +kernel

private theorem partSolo900k30_30_14 : entry policySolo900k30 30 32 52901 50076 5 0 = true := by decide +kernel

private theorem partSolo900k30_30_15 : entry policySolo900k30 30 32 50076 46941 5 0 = true := by decide +kernel

private theorem partSolo900k30_30_16 : entry policySolo900k30 30 32 46941 43667 5 0 = true := by decide +kernel

private theorem partSolo900k30_30_17 : entry policySolo900k30 30 32 43667 39657 5 0 = true := by decide +kernel

private theorem partSolo900k30_30_18 : entry policySolo900k30 30 32 39657 34987 5 0 = true := by decide +kernel

private theorem partSolo900k30_30_19 : entry policySolo900k30 30 32 34987 29357 5 0 = true := by decide +kernel

private theorem partSolo900k30_30_20 : entry policySolo900k30 30 32 29357 24005 4 0 = true := by decide +kernel

private theorem partSolo900k30_30_21 : entry policySolo900k30 30 32 24005 16416 4 0 = true := by decide +kernel

private theorem partSolo900k30_30_22 : entry policySolo900k30 30 32 16416 4282 4 0 = true := by decide +kernel

private theorem partSolo900k30_30_23 : entry policySolo900k30 30 32 4282 0 2 0 = true := by decide +kernel

theorem cSolo900k30_30 : Covers policySolo900k30 30 32 :=
  ChainAt.cons partSolo900k30_30_0 (ChainAt.cons partSolo900k30_30_1 (ChainAt.cons partSolo900k30_30_2 (ChainAt.cons partSolo900k30_30_3 (ChainAt.cons partSolo900k30_30_4 (ChainAt.cons partSolo900k30_30_5 (ChainAt.cons partSolo900k30_30_6 (ChainAt.cons partSolo900k30_30_7 (ChainAt.cons partSolo900k30_30_8 (ChainAt.cons partSolo900k30_30_9 (ChainAt.cons partSolo900k30_30_10 (ChainAt.cons partSolo900k30_30_11 (ChainAt.cons partSolo900k30_30_12 (ChainAt.cons partSolo900k30_30_13 (ChainAt.cons partSolo900k30_30_14 (ChainAt.cons partSolo900k30_30_15 (ChainAt.cons partSolo900k30_30_16 (ChainAt.cons partSolo900k30_30_17 (ChainAt.cons partSolo900k30_30_18 (ChainAt.cons partSolo900k30_30_19 (ChainAt.cons partSolo900k30_30_20 (ChainAt.cons partSolo900k30_30_21 (ChainAt.cons partSolo900k30_30_22 (ChainAt.endAt partSolo900k30_30_23)))))))))))))))))))))))

theorem tableSolo900k30 : Table policySolo900k30 30 32 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSolo900k30_30⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
