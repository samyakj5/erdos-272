module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 30 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir9b9n500k30 : Mid.Policy := ⟨500, 574, 30, 10, 17256, 95455, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partFir9b9n500k30_30_0 : entry policyFir9b9n500k30 30 30 254000 92545 1 1 = true := by decide +kernel

private theorem partFir9b9n500k30_30_1 : entry policyFir9b9n500k30 30 30 92545 56983 2 998 = true := by decide +kernel

private theorem partFir9b9n500k30_30_2 : entry policyFir9b9n500k30 30 30 56983 41409 3 998 = true := by decide +kernel

private theorem partFir9b9n500k30_30_3 : entry policyFir9b9n500k30 30 30 41409 34755 3 998 = true := by decide +kernel

private theorem partFir9b9n500k30_30_4 : entry policyFir9b9n500k30 30 30 34755 27563 4 998 = true := by decide +kernel

private theorem partFir9b9n500k30_30_5 : entry policyFir9b9n500k30 30 30 27563 24436 4 998 = true := by decide +kernel

private theorem partFir9b9n500k30_30_6 : entry policyFir9b9n500k30 30 30 24436 22737 5 998 = true := by decide +kernel

private theorem partFir9b9n500k30_30_7 : entry policyFir9b9n500k30 30 30 22737 21837 5 998 = true := by decide +kernel

private theorem partFir9b9n500k30_30_8 : entry policyFir9b9n500k30 30 30 21837 21341 5 998 = true := by decide +kernel

private theorem partFir9b9n500k30_30_9 : entry policyFir9b9n500k30 30 30 21341 21122 5 998 = true := by decide +kernel

private theorem partFir9b9n500k30_30_10 : entry policyFir9b9n500k30 30 30 21122 20290 5 998 = true := by decide +kernel

private theorem partFir9b9n500k30_30_11 : entry policyFir9b9n500k30 30 30 20290 19838 5 998 = true := by decide +kernel

private theorem partFir9b9n500k30_30_12 : entry policyFir9b9n500k30 30 30 19838 19618 5 998 = true := by decide +kernel

private theorem partFir9b9n500k30_30_13 : entry policyFir9b9n500k30 30 30 19618 18715 5 998 = true := by decide +kernel

private theorem partFir9b9n500k30_30_14 : entry policyFir9b9n500k30 30 30 18715 18119 5 998 = true := by decide +kernel

private theorem partFir9b9n500k30_30_15 : entry policyFir9b9n500k30 30 30 18119 17667 4 0 = true := by decide +kernel

private theorem partFir9b9n500k30_30_16 : entry policyFir9b9n500k30 30 30 17667 16139 4 0 = true := by decide +kernel

private theorem partFir9b9n500k30_30_17 : entry policyFir9b9n500k30 30 30 16139 13854 4 0 = true := by decide +kernel

private theorem partFir9b9n500k30_30_18 : entry policyFir9b9n500k30 30 30 13854 10538 4 0 = true := by decide +kernel

private theorem partFir9b9n500k30_30_19 : entry policyFir9b9n500k30 30 30 10538 6269 3 0 = true := by decide +kernel

private theorem partFir9b9n500k30_30_20 : entry policyFir9b9n500k30 30 30 6269 2003 2 0 = true := by decide +kernel

private theorem partFir9b9n500k30_30_21 : entry policyFir9b9n500k30 30 30 2003 0 1 1 = true := by decide +kernel

theorem cFir9b9n500k30_30 : Covers policyFir9b9n500k30 30 30 :=
  ChainAt.cons partFir9b9n500k30_30_0 (ChainAt.cons partFir9b9n500k30_30_1 (ChainAt.cons partFir9b9n500k30_30_2 (ChainAt.cons partFir9b9n500k30_30_3 (ChainAt.cons partFir9b9n500k30_30_4 (ChainAt.cons partFir9b9n500k30_30_5 (ChainAt.cons partFir9b9n500k30_30_6 (ChainAt.cons partFir9b9n500k30_30_7 (ChainAt.cons partFir9b9n500k30_30_8 (ChainAt.cons partFir9b9n500k30_30_9 (ChainAt.cons partFir9b9n500k30_30_10 (ChainAt.cons partFir9b9n500k30_30_11 (ChainAt.cons partFir9b9n500k30_30_12 (ChainAt.cons partFir9b9n500k30_30_13 (ChainAt.cons partFir9b9n500k30_30_14 (ChainAt.cons partFir9b9n500k30_30_15 (ChainAt.cons partFir9b9n500k30_30_16 (ChainAt.cons partFir9b9n500k30_30_17 (ChainAt.cons partFir9b9n500k30_30_18 (ChainAt.cons partFir9b9n500k30_30_19 (ChainAt.cons partFir9b9n500k30_30_20 (ChainAt.endAt partFir9b9n500k30_30_21)))))))))))))))))))))

theorem tableFir9b9n500k30 : Table policyFir9b9n500k30 30 30 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir9b9n500k30_30⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
