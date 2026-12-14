module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 740 through 775 with witness sizes from 22 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear740k22 : Mid.Policy := ⟨740, 775, 9, 5, 10298, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cPear740k22_22 : Covers policyPear740k22 22 23 := by
  refine ⟨[(111096,1,1),
    (72593,2,1),
    (55790,2,998),
    (38480,3,998),
    (27314,4,998),
    (20300,4,998),
    (15370,4,998),
    (11106,4,998),
    (5674,5,998),
    (0,2,0)],?_⟩
  decide +kernel

private theorem partPear740k22_24_0 : entry policyPear740k22 24 24 254000 143528 1 1 = true := by decide +kernel

private theorem partPear740k22_24_1 : entry policyPear740k22 24 24 143528 97127 2 1 = true := by decide +kernel

private theorem partPear740k22_24_2 : entry policyPear740k22 24 24 97127 76118 2 998 = true := by decide +kernel

private theorem partPear740k22_24_3 : entry policyPear740k22 24 24 76118 54201 3 998 = true := by decide +kernel

private theorem partPear740k22_24_4 : entry policyPear740k22 24 24 54201 41016 4 998 = true := by decide +kernel

private theorem partPear740k22_24_5 : entry policyPear740k22 24 24 41016 34875 4 998 = true := by decide +kernel

private theorem partPear740k22_24_6 : entry policyPear740k22 24 24 34875 30122 5 998 = true := by decide +kernel

private theorem partPear740k22_24_7 : entry policyPear740k22 24 24 30122 26802 5 998 = true := by decide +kernel

private theorem partPear740k22_24_8 : entry policyPear740k22 24 24 26802 24544 5 998 = true := by decide +kernel

private theorem partPear740k22_24_9 : entry policyPear740k22 24 24 24544 23358 5 998 = true := by decide +kernel

private theorem partPear740k22_24_10 : entry policyPear740k22 24 24 23358 21595 5 998 = true := by decide +kernel

private theorem partPear740k22_24_11 : entry policyPear740k22 24 24 21595 20576 5 998 = true := by decide +kernel

private theorem partPear740k22_24_12 : entry policyPear740k22 24 24 20576 19429 5 998 = true := by decide +kernel

private theorem partPear740k22_24_13 : entry policyPear740k22 24 24 19429 18725 4 0 = true := by decide +kernel

private theorem partPear740k22_24_14 : entry policyPear740k22 24 24 18725 16864 4 0 = true := by decide +kernel

private theorem partPear740k22_24_15 : entry policyPear740k22 24 24 16864 13463 4 0 = true := by decide +kernel

private theorem partPear740k22_24_16 : entry policyPear740k22 24 24 13463 7059 4 0 = true := by decide +kernel

private theorem partPear740k22_24_17 : entry policyPear740k22 24 24 7059 517 2 0 = true := by decide +kernel

private theorem partPear740k22_24_18 : entry policyPear740k22 24 24 517 0 1 1 = true := by decide +kernel

theorem cPear740k22_24 : Covers policyPear740k22 24 24 :=
  ChainAt.cons partPear740k22_24_0 (ChainAt.cons partPear740k22_24_1 (ChainAt.cons partPear740k22_24_2 (ChainAt.cons partPear740k22_24_3 (ChainAt.cons partPear740k22_24_4 (ChainAt.cons partPear740k22_24_5 (ChainAt.cons partPear740k22_24_6 (ChainAt.cons partPear740k22_24_7 (ChainAt.cons partPear740k22_24_8 (ChainAt.cons partPear740k22_24_9 (ChainAt.cons partPear740k22_24_10 (ChainAt.cons partPear740k22_24_11 (ChainAt.cons partPear740k22_24_12 (ChainAt.cons partPear740k22_24_13 (ChainAt.cons partPear740k22_24_14 (ChainAt.cons partPear740k22_24_15 (ChainAt.cons partPear740k22_24_16 (ChainAt.cons partPear740k22_24_17 (ChainAt.endAt partPear740k22_24_18))))))))))))))))))

theorem tablePear740k22 : Table policyPear740k22 22 24 := by
  intro h hh hm
  by_cases h22 : h ≤ 23
  · exact ⟨_,_,by omega,h22,cPear740k22_22⟩
  exact ⟨_,_,by omega,by omega,cPear740k22_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
