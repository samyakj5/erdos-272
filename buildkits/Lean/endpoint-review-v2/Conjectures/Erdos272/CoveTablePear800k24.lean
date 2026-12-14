module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 800 through 849 with witness sizes from 24 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear800k24 : Mid.Policy := ⟨800, 849, 9, 5, 9980, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cPear800k24_24 : Covers policyPear800k24 24 25 := by
  refine ⟨[(127750,1,1),
    (85961,2,1),
    (64803,2,998),
    (43792,3,998),
    (30817,4,998),
    (23867,4,998),
    (17291,5,998),
    (11402,5,998),
    (3069,4,0),
    (0,2,0)],?_⟩
  decide +kernel

private theorem partPear800k24_26_0 : entry policyPear800k24 26 26 254000 160250 1 1 = true := by decide +kernel

private theorem partPear800k24_26_1 : entry policyPear800k24 26 26 160250 101859 2 1 = true := by decide +kernel

private theorem partPear800k24_26_2 : entry policyPear800k24 26 26 101859 64055 3 998 = true := by decide +kernel

private theorem partPear800k24_26_3 : entry policyPear800k24 26 26 64055 45421 4 998 = true := by decide +kernel

private theorem partPear800k24_26_4 : entry policyPear800k24 26 26 45421 38029 4 998 = true := by decide +kernel

private theorem partPear800k24_26_5 : entry policyPear800k24 26 26 38029 31501 5 998 = true := by decide +kernel

private theorem partPear800k24_26_6 : entry policyPear800k24 26 26 31501 27508 5 998 = true := by decide +kernel

private theorem partPear800k24_26_7 : entry policyPear800k24 26 26 27508 25142 5 998 = true := by decide +kernel

private theorem partPear800k24_26_8 : entry policyPear800k24 26 26 25142 22868 5 0 = true := by decide +kernel

private theorem partPear800k24_26_9 : entry policyPear800k24 26 26 22868 19943 4 0 = true := by decide +kernel

private theorem partPear800k24_26_10 : entry policyPear800k24 26 26 19943 14751 4 0 = true := by decide +kernel

private theorem partPear800k24_26_11 : entry policyPear800k24 26 26 14751 5236 4 0 = true := by decide +kernel

private theorem partPear800k24_26_12 : entry policyPear800k24 26 26 5236 0 2 0 = true := by decide +kernel

theorem cPear800k24_26 : Covers policyPear800k24 26 26 :=
  ChainAt.cons partPear800k24_26_0 (ChainAt.cons partPear800k24_26_1 (ChainAt.cons partPear800k24_26_2 (ChainAt.cons partPear800k24_26_3 (ChainAt.cons partPear800k24_26_4 (ChainAt.cons partPear800k24_26_5 (ChainAt.cons partPear800k24_26_6 (ChainAt.cons partPear800k24_26_7 (ChainAt.cons partPear800k24_26_8 (ChainAt.cons partPear800k24_26_9 (ChainAt.cons partPear800k24_26_10 (ChainAt.cons partPear800k24_26_11 (ChainAt.endAt partPear800k24_26_12))))))))))))

theorem tablePear800k24 : Table policyPear800k24 24 26 := by
  intro h hh hm
  by_cases h24 : h ≤ 25
  · exact ⟨_,_,by omega,h24,cPear800k24_24⟩
  exact ⟨_,_,by omega,by omega,cPear800k24_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
