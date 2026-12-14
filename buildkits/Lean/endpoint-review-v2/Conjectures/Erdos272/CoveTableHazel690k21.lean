module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 739 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyHazel690k21 : Mid.Policy := ⟨690, 739, 8, 5, 10455, 95000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partHazel690k21_21_0 : entry policyHazel690k21 21 21 254000 144131 1 1 = true := by decide +kernel

private theorem partHazel690k21_21_1 : entry policyHazel690k21 21 21 144131 97947 2 1 = true := by decide +kernel

private theorem partHazel690k21_21_2 : entry policyHazel690k21 21 21 97947 75066 2 998 = true := by decide +kernel

private theorem partHazel690k21_21_3 : entry policyHazel690k21 21 21 75066 52533 3 998 = true := by decide +kernel

private theorem partHazel690k21_21_4 : entry policyHazel690k21 21 21 52533 39094 4 998 = true := by decide +kernel

private theorem partHazel690k21_21_5 : entry policyHazel690k21 21 21 39094 32162 4 998 = true := by decide +kernel

private theorem partHazel690k21_21_6 : entry policyHazel690k21 21 21 32162 27763 4 998 = true := by decide +kernel

private theorem partHazel690k21_21_7 : entry policyHazel690k21 21 21 27763 24572 4 998 = true := by decide +kernel

private theorem partHazel690k21_21_8 : entry policyHazel690k21 21 21 24572 20679 5 998 = true := by decide +kernel

private theorem partHazel690k21_21_9 : entry policyHazel690k21 21 21 20679 16912 5 998 = true := by decide +kernel

private theorem partHazel690k21_21_10 : entry policyHazel690k21 21 21 16912 12771 4 0 = true := by decide +kernel

private theorem partHazel690k21_21_11 : entry policyHazel690k21 21 21 12771 5181 3 0 = true := by decide +kernel

private theorem partHazel690k21_21_12 : entry policyHazel690k21 21 21 5181 0 2 0 = true := by decide +kernel

theorem cHazel690k21_21 : Covers policyHazel690k21 21 21 :=
  ChainAt.cons partHazel690k21_21_0 (ChainAt.cons partHazel690k21_21_1 (ChainAt.cons partHazel690k21_21_2 (ChainAt.cons partHazel690k21_21_3 (ChainAt.cons partHazel690k21_21_4 (ChainAt.cons partHazel690k21_21_5 (ChainAt.cons partHazel690k21_21_6 (ChainAt.cons partHazel690k21_21_7 (ChainAt.cons partHazel690k21_21_8 (ChainAt.cons partHazel690k21_21_9 (ChainAt.cons partHazel690k21_21_10 (ChainAt.cons partHazel690k21_21_11 (ChainAt.endAt partHazel690k21_21_12))))))))))))

theorem tableHazel690k21 : Table policyHazel690k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cHazel690k21_21⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
