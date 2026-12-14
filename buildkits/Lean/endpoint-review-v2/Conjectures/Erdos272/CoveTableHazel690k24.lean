module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 725 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyHazel690k24 : Mid.Policy := ⟨690, 725, 8, 5, 11039, 95000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partHazel690k24_24_0 : entry policyHazel690k24 24 24 254000 184711 1 1 = true := by decide +kernel

private theorem partHazel690k24_24_1 : entry policyHazel690k24 24 24 184711 115535 2 1 = true := by decide +kernel

private theorem partHazel690k24_24_2 : entry policyHazel690k24 24 24 115535 85077 3 1 = true := by decide +kernel

private theorem partHazel690k24_24_3 : entry policyHazel690k24 24 24 85077 66256 3 998 = true := by decide +kernel

private theorem partHazel690k24_24_4 : entry policyHazel690k24 24 24 66256 51881 4 998 = true := by decide +kernel

private theorem partHazel690k24_24_5 : entry policyHazel690k24 24 24 51881 45792 4 998 = true := by decide +kernel

private theorem partHazel690k24_24_6 : entry policyHazel690k24 24 24 45792 40778 5 998 = true := by decide +kernel

private theorem partHazel690k24_24_7 : entry policyHazel690k24 24 24 40778 37792 5 998 = true := by decide +kernel

private theorem partHazel690k24_24_8 : entry policyHazel690k24 24 24 37792 35823 5 998 = true := by decide +kernel

private theorem partHazel690k24_24_9 : entry policyHazel690k24 24 24 35823 34775 5 998 = true := by decide +kernel

private theorem partHazel690k24_24_10 : entry policyHazel690k24 24 24 34775 34252 5 998 = true := by decide +kernel

private theorem partHazel690k24_24_11 : entry policyHazel690k24 24 24 34252 33420 5 998 = true := by decide +kernel

private theorem partHazel690k24_24_12 : entry policyHazel690k24 24 24 33420 32425 5 998 = true := by decide +kernel

private theorem partHazel690k24_24_13 : entry policyHazel690k24 24 24 32425 31316 5 0 = true := by decide +kernel

private theorem partHazel690k24_24_14 : entry policyHazel690k24 24 24 31316 30045 4 0 = true := by decide +kernel

private theorem partHazel690k24_24_15 : entry policyHazel690k24 24 24 30045 27538 4 0 = true := by decide +kernel

private theorem partHazel690k24_24_16 : entry policyHazel690k24 24 24 27538 23779 4 0 = true := by decide +kernel

private theorem partHazel690k24_24_17 : entry policyHazel690k24 24 24 23779 17207 4 0 = true := by decide +kernel

private theorem partHazel690k24_24_18 : entry policyHazel690k24 24 24 17207 8303 3 0 = true := by decide +kernel

private theorem partHazel690k24_24_19 : entry policyHazel690k24 24 24 8303 0 2 0 = true := by decide +kernel

theorem cHazel690k24_24 : Covers policyHazel690k24 24 24 :=
  ChainAt.cons partHazel690k24_24_0 (ChainAt.cons partHazel690k24_24_1 (ChainAt.cons partHazel690k24_24_2 (ChainAt.cons partHazel690k24_24_3 (ChainAt.cons partHazel690k24_24_4 (ChainAt.cons partHazel690k24_24_5 (ChainAt.cons partHazel690k24_24_6 (ChainAt.cons partHazel690k24_24_7 (ChainAt.cons partHazel690k24_24_8 (ChainAt.cons partHazel690k24_24_9 (ChainAt.cons partHazel690k24_24_10 (ChainAt.cons partHazel690k24_24_11 (ChainAt.cons partHazel690k24_24_12 (ChainAt.cons partHazel690k24_24_13 (ChainAt.cons partHazel690k24_24_14 (ChainAt.cons partHazel690k24_24_15 (ChainAt.cons partHazel690k24_24_16 (ChainAt.cons partHazel690k24_24_17 (ChainAt.cons partHazel690k24_24_18 (ChainAt.endAt partHazel690k24_24_19)))))))))))))))))))

theorem tableHazel690k24 : Table policyHazel690k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cHazel690k24_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
