module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 700 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyHazel690k25 : Mid.Policy := ⟨690, 700, 8, 5, 11250, 95000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partHazel690k25_25_0 : entry policyHazel690k25 25 25 254000 225290 1 1 = true := by decide +kernel

private theorem partHazel690k25_25_1 : entry policyHazel690k25 25 25 225290 137028 2 1 = true := by decide +kernel

private theorem partHazel690k25_25_2 : entry policyHazel690k25 25 25 137028 110769 3 1 = true := by decide +kernel

private theorem partHazel690k25_25_3 : entry policyHazel690k25 25 25 110769 95527 3 1 = true := by decide +kernel

private theorem partHazel690k25_25_4 : entry policyHazel690k25 25 25 95527 70711 4 998 = true := by decide +kernel

private theorem partHazel690k25_25_5 : entry policyHazel690k25 25 25 70711 61915 4 998 = true := by decide +kernel

private theorem partHazel690k25_25_6 : entry policyHazel690k25 25 25 61915 55320 5 998 = true := by decide +kernel

private theorem partHazel690k25_25_7 : entry policyHazel690k25 25 25 55320 52334 5 998 = true := by decide +kernel

private theorem partHazel690k25_25_8 : entry policyHazel690k25 25 25 52334 50859 5 998 = true := by decide +kernel

private theorem partHazel690k25_25_9 : entry policyHazel690k25 25 25 50859 50227 5 998 = true := by decide +kernel

private theorem partHazel690k25_25_10 : entry policyHazel690k25 25 25 50227 49971 5 0 = true := by decide +kernel

private theorem partHazel690k25_25_11 : entry policyHazel690k25 25 25 49971 49663 5 0 = true := by decide +kernel

private theorem partHazel690k25_25_12 : entry policyHazel690k25 25 25 49663 49349 5 0 = true := by decide +kernel

private theorem partHazel690k25_25_13 : entry policyHazel690k25 25 25 49349 48908 5 0 = true := by decide +kernel

private theorem partHazel690k25_25_14 : entry policyHazel690k25 25 25 48908 48423 5 0 = true := by decide +kernel

private theorem partHazel690k25_25_15 : entry policyHazel690k25 25 25 48423 47744 5 0 = true := by decide +kernel

private theorem partHazel690k25_25_16 : entry policyHazel690k25 25 25 47744 46958 5 0 = true := by decide +kernel

private theorem partHazel690k25_25_17 : entry policyHazel690k25 25 25 46958 45678 5 0 = true := by decide +kernel

private theorem partHazel690k25_25_18 : entry policyHazel690k25 25 25 45678 44214 5 0 = true := by decide +kernel

private theorem partHazel690k25_25_19 : entry policyHazel690k25 25 25 44214 42496 5 0 = true := by decide +kernel

private theorem partHazel690k25_25_20 : entry policyHazel690k25 25 25 42496 39979 5 0 = true := by decide +kernel

private theorem partHazel690k25_25_21 : entry policyHazel690k25 25 25 39979 37597 4 0 = true := by decide +kernel

private theorem partHazel690k25_25_22 : entry policyHazel690k25 25 25 37597 34525 4 0 = true := by decide +kernel

private theorem partHazel690k25_25_23 : entry policyHazel690k25 25 25 34525 29860 4 0 = true := by decide +kernel

private theorem partHazel690k25_25_24 : entry policyHazel690k25 25 25 29860 22885 4 0 = true := by decide +kernel

private theorem partHazel690k25_25_25 : entry policyHazel690k25 25 25 22885 11410 4 0 = true := by decide +kernel

private theorem partHazel690k25_25_26 : entry policyHazel690k25 25 25 11410 1649 2 0 = true := by decide +kernel

private theorem partHazel690k25_25_27 : entry policyHazel690k25 25 25 1649 0 1 1 = true := by decide +kernel

theorem cHazel690k25_25 : Covers policyHazel690k25 25 25 :=
  ChainAt.cons partHazel690k25_25_0 (ChainAt.cons partHazel690k25_25_1 (ChainAt.cons partHazel690k25_25_2 (ChainAt.cons partHazel690k25_25_3 (ChainAt.cons partHazel690k25_25_4 (ChainAt.cons partHazel690k25_25_5 (ChainAt.cons partHazel690k25_25_6 (ChainAt.cons partHazel690k25_25_7 (ChainAt.cons partHazel690k25_25_8 (ChainAt.cons partHazel690k25_25_9 (ChainAt.cons partHazel690k25_25_10 (ChainAt.cons partHazel690k25_25_11 (ChainAt.cons partHazel690k25_25_12 (ChainAt.cons partHazel690k25_25_13 (ChainAt.cons partHazel690k25_25_14 (ChainAt.cons partHazel690k25_25_15 (ChainAt.cons partHazel690k25_25_16 (ChainAt.cons partHazel690k25_25_17 (ChainAt.cons partHazel690k25_25_18 (ChainAt.cons partHazel690k25_25_19 (ChainAt.cons partHazel690k25_25_20 (ChainAt.cons partHazel690k25_25_21 (ChainAt.cons partHazel690k25_25_22 (ChainAt.cons partHazel690k25_25_23 (ChainAt.cons partHazel690k25_25_24 (ChainAt.cons partHazel690k25_25_25 (ChainAt.cons partHazel690k25_25_26 (ChainAt.endAt partHazel690k25_25_27)))))))))))))))))))))))))))

theorem tableHazel690k25 : Table policyHazel690k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cHazel690k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
