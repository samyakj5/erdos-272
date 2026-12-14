module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 725 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyHazel690k27 : Mid.Policy := ⟨690, 725, 8, 5, 11778, 95000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partHazel690k27_27_0 : entry policyHazel690k27 27 27 254000 157146 2 1 = true := by decide +kernel

private theorem partHazel690k27_27_1 : entry policyHazel690k27 27 27 157146 124435 3 1 = true := by decide +kernel

private theorem partHazel690k27_27_2 : entry policyHazel690k27 27 27 124435 103764 4 1 = true := by decide +kernel

private theorem partHazel690k27_27_3 : entry policyHazel690k27 27 27 103764 85259 4 998 = true := by decide +kernel

private theorem partHazel690k27_27_4 : entry policyHazel690k27 27 27 85259 74542 5 998 = true := by decide +kernel

private theorem partHazel690k27_27_5 : entry policyHazel690k27 27 27 74542 70329 5 998 = true := by decide +kernel

private theorem partHazel690k27_27_6 : entry policyHazel690k27 27 27 70329 67546 5 0 = true := by decide +kernel

private theorem partHazel690k27_27_7 : entry policyHazel690k27 27 27 67546 64604 5 0 = true := by decide +kernel

private theorem partHazel690k27_27_8 : entry policyHazel690k27 27 27 64604 61572 5 0 = true := by decide +kernel

private theorem partHazel690k27_27_9 : entry policyHazel690k27 27 27 61572 58204 5 0 = true := by decide +kernel

private theorem partHazel690k27_27_10 : entry policyHazel690k27 27 27 58204 54636 5 0 = true := by decide +kernel

private theorem partHazel690k27_27_11 : entry policyHazel690k27 27 27 54636 50862 5 0 = true := by decide +kernel

private theorem partHazel690k27_27_12 : entry policyHazel690k27 27 27 50862 46330 5 0 = true := by decide +kernel

private theorem partHazel690k27_27_13 : entry policyHazel690k27 27 27 46330 41016 5 0 = true := by decide +kernel

private theorem partHazel690k27_27_14 : entry policyHazel690k27 27 27 41016 36251 4 0 = true := by decide +kernel

private theorem partHazel690k27_27_15 : entry policyHazel690k27 27 27 36251 29808 4 0 = true := by decide +kernel

private theorem partHazel690k27_27_16 : entry policyHazel690k27 27 27 29808 20982 4 0 = true := by decide +kernel

private theorem partHazel690k27_27_17 : entry policyHazel690k27 27 27 20982 11003 3 0 = true := by decide +kernel

private theorem partHazel690k27_27_18 : entry policyHazel690k27 27 27 11003 0 2 0 = true := by decide +kernel

theorem cHazel690k27_27 : Covers policyHazel690k27 27 27 :=
  ChainAt.cons partHazel690k27_27_0 (ChainAt.cons partHazel690k27_27_1 (ChainAt.cons partHazel690k27_27_2 (ChainAt.cons partHazel690k27_27_3 (ChainAt.cons partHazel690k27_27_4 (ChainAt.cons partHazel690k27_27_5 (ChainAt.cons partHazel690k27_27_6 (ChainAt.cons partHazel690k27_27_7 (ChainAt.cons partHazel690k27_27_8 (ChainAt.cons partHazel690k27_27_9 (ChainAt.cons partHazel690k27_27_10 (ChainAt.cons partHazel690k27_27_11 (ChainAt.cons partHazel690k27_27_12 (ChainAt.cons partHazel690k27_27_13 (ChainAt.cons partHazel690k27_27_14 (ChainAt.cons partHazel690k27_27_15 (ChainAt.cons partHazel690k27_27_16 (ChainAt.cons partHazel690k27_27_17 (ChainAt.endAt partHazel690k27_27_18))))))))))))))))))

theorem tableHazel690k27 : Table policyHazel690k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cHazel690k27_27⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
