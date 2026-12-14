module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 28 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir8b9n500k28 : Mid.Policy := ⟨500, 574, 28, 10, 16721, 93762, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partFir8b9n500k28_28_0 : entry policyFir8b9n500k28 28 28 254000 90238 1 1 = true := by decide +kernel

private theorem partFir8b9n500k28_28_1 : entry policyFir8b9n500k28 28 28 90238 55850 2 998 = true := by decide +kernel

private theorem partFir8b9n500k28_28_2 : entry policyFir8b9n500k28 28 28 55850 40382 3 998 = true := by decide +kernel

private theorem partFir8b9n500k28_28_3 : entry policyFir8b9n500k28 28 28 40382 34590 3 998 = true := by decide +kernel

private theorem partFir8b9n500k28_28_4 : entry policyFir8b9n500k28 28 28 34590 27732 4 998 = true := by decide +kernel

private theorem partFir8b9n500k28_28_5 : entry policyFir8b9n500k28 28 28 27732 23602 4 998 = true := by decide +kernel

private theorem partFir8b9n500k28_28_6 : entry policyFir8b9n500k28 28 28 23602 21695 4 998 = true := by decide +kernel

private theorem partFir8b9n500k28_28_7 : entry policyFir8b9n500k28 28 28 21695 20835 4 998 = true := by decide +kernel

private theorem partFir8b9n500k28_28_8 : entry policyFir8b9n500k28 28 28 20835 20184 5 998 = true := by decide +kernel

private theorem partFir8b9n500k28_28_9 : entry policyFir8b9n500k28 28 28 20184 19802 5 998 = true := by decide +kernel

private theorem partFir8b9n500k28_28_10 : entry policyFir8b9n500k28 28 28 19802 19627 5 998 = true := by decide +kernel

private theorem partFir8b9n500k28_28_11 : entry policyFir8b9n500k28 28 28 19627 19008 4 998 = true := by decide +kernel

private theorem partFir8b9n500k28_28_12 : entry policyFir8b9n500k28 28 28 19008 18322 5 998 = true := by decide +kernel

private theorem partFir8b9n500k28_28_13 : entry policyFir8b9n500k28 28 28 18322 17934 5 998 = true := by decide +kernel

private theorem partFir8b9n500k28_28_14 : entry policyFir8b9n500k28 28 28 17934 17070 4 998 = true := by decide +kernel

private theorem partFir8b9n500k28_28_15 : entry policyFir8b9n500k28 28 28 17070 16347 5 998 = true := by decide +kernel

private theorem partFir8b9n500k28_28_16 : entry policyFir8b9n500k28 28 28 16347 15819 5 998 = true := by decide +kernel

private theorem partFir8b9n500k28_28_17 : entry policyFir8b9n500k28 28 28 15819 14735 4 998 = true := by decide +kernel

private theorem partFir8b9n500k28_28_18 : entry policyFir8b9n500k28 28 28 14735 13208 4 0 = true := by decide +kernel

private theorem partFir8b9n500k28_28_19 : entry policyFir8b9n500k28 28 28 13208 10751 4 0 = true := by decide +kernel

private theorem partFir8b9n500k28_28_20 : entry policyFir8b9n500k28 28 28 10751 7483 3 0 = true := by decide +kernel

private theorem partFir8b9n500k28_28_21 : entry policyFir8b9n500k28 28 28 7483 1048 3 0 = true := by decide +kernel

private theorem partFir8b9n500k28_28_22 : entry policyFir8b9n500k28 28 28 1048 0 1 1 = true := by decide +kernel

theorem cFir8b9n500k28_28 : Covers policyFir8b9n500k28 28 28 :=
  ChainAt.cons partFir8b9n500k28_28_0 (ChainAt.cons partFir8b9n500k28_28_1 (ChainAt.cons partFir8b9n500k28_28_2 (ChainAt.cons partFir8b9n500k28_28_3 (ChainAt.cons partFir8b9n500k28_28_4 (ChainAt.cons partFir8b9n500k28_28_5 (ChainAt.cons partFir8b9n500k28_28_6 (ChainAt.cons partFir8b9n500k28_28_7 (ChainAt.cons partFir8b9n500k28_28_8 (ChainAt.cons partFir8b9n500k28_28_9 (ChainAt.cons partFir8b9n500k28_28_10 (ChainAt.cons partFir8b9n500k28_28_11 (ChainAt.cons partFir8b9n500k28_28_12 (ChainAt.cons partFir8b9n500k28_28_13 (ChainAt.cons partFir8b9n500k28_28_14 (ChainAt.cons partFir8b9n500k28_28_15 (ChainAt.cons partFir8b9n500k28_28_16 (ChainAt.cons partFir8b9n500k28_28_17 (ChainAt.cons partFir8b9n500k28_28_18 (ChainAt.cons partFir8b9n500k28_28_19 (ChainAt.cons partFir8b9n500k28_28_20 (ChainAt.cons partFir8b9n500k28_28_21 (ChainAt.endAt partFir8b9n500k28_28_22))))))))))))))))))))))

theorem tableFir8b9n500k28 : Table policyFir8b9n500k28 28 28 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir8b9n500k28_28⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
