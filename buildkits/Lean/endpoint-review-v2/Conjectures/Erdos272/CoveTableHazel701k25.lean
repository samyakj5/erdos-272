module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 701 through 717 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyHazel701k25 : Mid.Policy := ⟨701, 717, 8, 5, 11124, 95000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partHazel701k25_25_0 : entry policyHazel701k25 25 25 254000 220265 1 1 = true := by decide +kernel

private theorem partHazel701k25_25_1 : entry policyHazel701k25 25 25 220265 133253 2 1 = true := by decide +kernel

private theorem partHazel701k25_25_2 : entry policyHazel701k25 25 25 133253 106774 3 1 = true := by decide +kernel

private theorem partHazel701k25_25_3 : entry policyHazel701k25 25 25 106774 82801 3 998 = true := by decide +kernel

private theorem partHazel701k25_25_4 : entry policyHazel701k25 25 25 82801 64945 4 998 = true := by decide +kernel

private theorem partHazel701k25_25_5 : entry policyHazel701k25 25 25 64945 55175 5 998 = true := by decide +kernel

private theorem partHazel701k25_25_6 : entry policyHazel701k25 25 25 55175 50805 5 998 = true := by decide +kernel

private theorem partHazel701k25_25_7 : entry policyHazel701k25 25 25 50805 48479 5 998 = true := by decide +kernel

private theorem partHazel701k25_25_8 : entry policyHazel701k25 25 25 48479 47546 5 998 = true := by decide +kernel

private theorem partHazel701k25_25_9 : entry policyHazel701k25 25 25 47546 46816 5 0 = true := by decide +kernel

private theorem partHazel701k25_25_10 : entry policyHazel701k25 25 25 46816 45937 5 0 = true := by decide +kernel

private theorem partHazel701k25_25_11 : entry policyHazel701k25 25 25 45937 44546 5 0 = true := by decide +kernel

private theorem partHazel701k25_25_12 : entry policyHazel701k25 25 25 44546 42943 5 0 = true := by decide +kernel

private theorem partHazel701k25_25_13 : entry policyHazel701k25 25 25 42943 40997 5 0 = true := by decide +kernel

private theorem partHazel701k25_25_14 : entry policyHazel701k25 25 25 40997 38224 5 0 = true := by decide +kernel

private theorem partHazel701k25_25_15 : entry policyHazel701k25 25 25 38224 35593 4 0 = true := by decide +kernel

private theorem partHazel701k25_25_16 : entry policyHazel701k25 25 25 35593 31495 4 0 = true := by decide +kernel

private theorem partHazel701k25_25_17 : entry policyHazel701k25 25 25 31495 25324 4 0 = true := by decide +kernel

private theorem partHazel701k25_25_18 : entry policyHazel701k25 25 25 25324 15781 4 0 = true := by decide +kernel

private theorem partHazel701k25_25_19 : entry policyHazel701k25 25 25 15781 2641 3 0 = true := by decide +kernel

private theorem partHazel701k25_25_20 : entry policyHazel701k25 25 25 2641 0 1 1 = true := by decide +kernel

theorem cHazel701k25_25 : Covers policyHazel701k25 25 25 :=
  ChainAt.cons partHazel701k25_25_0 (ChainAt.cons partHazel701k25_25_1 (ChainAt.cons partHazel701k25_25_2 (ChainAt.cons partHazel701k25_25_3 (ChainAt.cons partHazel701k25_25_4 (ChainAt.cons partHazel701k25_25_5 (ChainAt.cons partHazel701k25_25_6 (ChainAt.cons partHazel701k25_25_7 (ChainAt.cons partHazel701k25_25_8 (ChainAt.cons partHazel701k25_25_9 (ChainAt.cons partHazel701k25_25_10 (ChainAt.cons partHazel701k25_25_11 (ChainAt.cons partHazel701k25_25_12 (ChainAt.cons partHazel701k25_25_13 (ChainAt.cons partHazel701k25_25_14 (ChainAt.cons partHazel701k25_25_15 (ChainAt.cons partHazel701k25_25_16 (ChainAt.cons partHazel701k25_25_17 (ChainAt.cons partHazel701k25_25_18 (ChainAt.cons partHazel701k25_25_19 (ChainAt.endAt partHazel701k25_25_20))))))))))))))))))))

theorem tableHazel701k25 : Table policyHazel701k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cHazel701k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
