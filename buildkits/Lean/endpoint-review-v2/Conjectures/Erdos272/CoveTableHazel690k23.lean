module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 706 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyHazel690k23 : Mid.Policy := ⟨690, 706, 8, 5, 10778, 95000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partHazel690k23_23_0 : entry policyHazel690k23 23 23 254000 183262 1 1 = true := by decide +kernel

private theorem partHazel690k23_23_1 : entry policyHazel690k23 23 23 183262 117435 2 1 = true := by decide +kernel

private theorem partHazel690k23_23_2 : entry policyHazel690k23 23 23 117435 88193 3 1 = true := by decide +kernel

private theorem partHazel690k23_23_3 : entry policyHazel690k23 23 23 88193 66445 3 998 = true := by decide +kernel

private theorem partHazel690k23_23_4 : entry policyHazel690k23 23 23 66445 51610 4 998 = true := by decide +kernel

private theorem partHazel690k23_23_5 : entry policyHazel690k23 23 23 51610 45055 4 998 = true := by decide +kernel

private theorem partHazel690k23_23_6 : entry policyHazel690k23 23 23 45055 40130 5 998 = true := by decide +kernel

private theorem partHazel690k23_23_7 : entry policyHazel690k23 23 23 40130 36993 5 998 = true := by decide +kernel

private theorem partHazel690k23_23_8 : entry policyHazel690k23 23 23 36993 34960 5 998 = true := by decide +kernel

private theorem partHazel690k23_23_9 : entry policyHazel690k23 23 23 34960 33820 5 998 = true := by decide +kernel

private theorem partHazel690k23_23_10 : entry policyHazel690k23 23 23 33820 33269 5 998 = true := by decide +kernel

private theorem partHazel690k23_23_11 : entry policyHazel690k23 23 23 33269 32996 5 998 = true := by decide +kernel

private theorem partHazel690k23_23_12 : entry policyHazel690k23 23 23 32996 32865 5 998 = true := by decide +kernel

private theorem partHazel690k23_23_13 : entry policyHazel690k23 23 23 32865 32796 5 998 = true := by decide +kernel

private theorem partHazel690k23_23_14 : entry policyHazel690k23 23 23 32796 31636 5 998 = true := by decide +kernel

private theorem partHazel690k23_23_15 : entry policyHazel690k23 23 23 31636 31027 5 998 = true := by decide +kernel

private theorem partHazel690k23_23_16 : entry policyHazel690k23 23 23 31027 30724 5 998 = true := by decide +kernel

private theorem partHazel690k23_23_17 : entry policyHazel690k23 23 23 30724 30505 4 0 = true := by decide +kernel

private theorem partHazel690k23_23_18 : entry policyHazel690k23 23 23 30505 30173 4 0 = true := by decide +kernel

private theorem partHazel690k23_23_19 : entry policyHazel690k23 23 23 30173 29684 4 0 = true := by decide +kernel

private theorem partHazel690k23_23_20 : entry policyHazel690k23 23 23 29684 28961 4 0 = true := by decide +kernel

private theorem partHazel690k23_23_21 : entry policyHazel690k23 23 23 28961 27837 4 0 = true := by decide +kernel

private theorem partHazel690k23_23_22 : entry policyHazel690k23 23 23 27837 25496 4 0 = true := by decide +kernel

private theorem partHazel690k23_23_23 : entry policyHazel690k23 23 23 25496 21723 4 0 = true := by decide +kernel

private theorem partHazel690k23_23_24 : entry policyHazel690k23 23 23 21723 14060 4 0 = true := by decide +kernel

private theorem partHazel690k23_23_25 : entry policyHazel690k23 23 23 14060 2270 3 0 = true := by decide +kernel

private theorem partHazel690k23_23_26 : entry policyHazel690k23 23 23 2270 0 1 1 = true := by decide +kernel

theorem cHazel690k23_23 : Covers policyHazel690k23 23 23 :=
  ChainAt.cons partHazel690k23_23_0 (ChainAt.cons partHazel690k23_23_1 (ChainAt.cons partHazel690k23_23_2 (ChainAt.cons partHazel690k23_23_3 (ChainAt.cons partHazel690k23_23_4 (ChainAt.cons partHazel690k23_23_5 (ChainAt.cons partHazel690k23_23_6 (ChainAt.cons partHazel690k23_23_7 (ChainAt.cons partHazel690k23_23_8 (ChainAt.cons partHazel690k23_23_9 (ChainAt.cons partHazel690k23_23_10 (ChainAt.cons partHazel690k23_23_11 (ChainAt.cons partHazel690k23_23_12 (ChainAt.cons partHazel690k23_23_13 (ChainAt.cons partHazel690k23_23_14 (ChainAt.cons partHazel690k23_23_15 (ChainAt.cons partHazel690k23_23_16 (ChainAt.cons partHazel690k23_23_17 (ChainAt.cons partHazel690k23_23_18 (ChainAt.cons partHazel690k23_23_19 (ChainAt.cons partHazel690k23_23_20 (ChainAt.cons partHazel690k23_23_21 (ChainAt.cons partHazel690k23_23_22 (ChainAt.cons partHazel690k23_23_23 (ChainAt.cons partHazel690k23_23_24 (ChainAt.cons partHazel690k23_23_25 (ChainAt.endAt partHazel690k23_23_26))))))))))))))))))))))))))

theorem tableHazel690k23 : Table policyHazel690k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cHazel690k23_23⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
