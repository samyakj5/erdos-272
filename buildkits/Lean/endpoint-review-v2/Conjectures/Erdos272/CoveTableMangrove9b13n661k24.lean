module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 661 through 689 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove9b13n661k24 : Mid.Policy := ⟨661, 689, 24, 14, 11479, 92391, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove9b13n661k24_24_0 : entry policyMangrove9b13n661k24 24 24 254000 161770 1 1 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_1 : entry policyMangrove9b13n661k24 24 24 161770 104217 2 1 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_2 : entry policyMangrove9b13n661k24 24 24 104217 67406 3 998 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_3 : entry policyMangrove9b13n661k24 24 24 67406 49388 4 998 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_4 : entry policyMangrove9b13n661k24 24 24 49388 41693 4 998 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_5 : entry policyMangrove9b13n661k24 24 24 41693 36989 5 998 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_6 : entry policyMangrove9b13n661k24 24 24 36989 34082 5 998 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_7 : entry policyMangrove9b13n661k24 24 24 34082 31441 5 998 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_8 : entry policyMangrove9b13n661k24 24 24 31441 29500 5 998 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_9 : entry policyMangrove9b13n661k24 24 24 29500 28526 5 998 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_10 : entry policyMangrove9b13n661k24 24 24 28526 28021 5 998 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_11 : entry policyMangrove9b13n661k24 24 24 28021 27760 4 0 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_12 : entry policyMangrove9b13n661k24 24 24 27760 27330 4 0 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_13 : entry policyMangrove9b13n661k24 24 24 27330 26708 4 0 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_14 : entry policyMangrove9b13n661k24 24 24 26708 25026 4 0 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_15 : entry policyMangrove9b13n661k24 24 24 25026 22477 4 0 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_16 : entry policyMangrove9b13n661k24 24 24 22477 17742 4 0 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_17 : entry policyMangrove9b13n661k24 24 24 17742 9083 4 0 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_18 : entry policyMangrove9b13n661k24 24 24 9083 270 2 0 = true := by decide +kernel

private theorem partMangrove9b13n661k24_24_19 : entry policyMangrove9b13n661k24 24 24 270 0 1 1 = true := by decide +kernel

theorem cMangrove9b13n661k24_24 : Covers policyMangrove9b13n661k24 24 24 :=
  ChainAt.cons partMangrove9b13n661k24_24_0 (ChainAt.cons partMangrove9b13n661k24_24_1 (ChainAt.cons partMangrove9b13n661k24_24_2 (ChainAt.cons partMangrove9b13n661k24_24_3 (ChainAt.cons partMangrove9b13n661k24_24_4 (ChainAt.cons partMangrove9b13n661k24_24_5 (ChainAt.cons partMangrove9b13n661k24_24_6 (ChainAt.cons partMangrove9b13n661k24_24_7 (ChainAt.cons partMangrove9b13n661k24_24_8 (ChainAt.cons partMangrove9b13n661k24_24_9 (ChainAt.cons partMangrove9b13n661k24_24_10 (ChainAt.cons partMangrove9b13n661k24_24_11 (ChainAt.cons partMangrove9b13n661k24_24_12 (ChainAt.cons partMangrove9b13n661k24_24_13 (ChainAt.cons partMangrove9b13n661k24_24_14 (ChainAt.cons partMangrove9b13n661k24_24_15 (ChainAt.cons partMangrove9b13n661k24_24_16 (ChainAt.cons partMangrove9b13n661k24_24_17 (ChainAt.cons partMangrove9b13n661k24_24_18 (ChainAt.endAt partMangrove9b13n661k24_24_19)))))))))))))))))))

theorem tableMangrove9b13n661k24 : Table policyMangrove9b13n661k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove9b13n661k24_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
