module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 740 through 799 with witness sizes from 39 to 46. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear740k39 : Mid.Policy := ⟨740, 799, 2, 1, 13938, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partPear740k39_39_0 : entry policyPear740k39 39 43 254000 168085 3 0 = true := by decide +kernel

private theorem partPear740k39_39_1 : entry policyPear740k39 39 43 168085 137470 4 0 = true := by decide +kernel

private theorem partPear740k39_39_2 : entry policyPear740k39 39 43 137470 120845 4 0 = true := by decide +kernel

private theorem partPear740k39_39_3 : entry policyPear740k39 39 43 120845 104981 4 0 = true := by decide +kernel

private theorem partPear740k39_39_4 : entry policyPear740k39 39 43 104981 88565 4 0 = true := by decide +kernel

private theorem partPear740k39_39_5 : entry policyPear740k39 39 43 88565 76557 4 0 = true := by decide +kernel

private theorem partPear740k39_39_6 : entry policyPear740k39 39 43 76557 64057 5 0 = true := by decide +kernel

private theorem partPear740k39_39_7 : entry policyPear740k39 39 43 64057 54702 5 0 = true := by decide +kernel

private theorem partPear740k39_39_8 : entry policyPear740k39 39 43 54702 47641 5 0 = true := by decide +kernel

private theorem partPear740k39_39_9 : entry policyPear740k39 39 43 47641 41561 5 0 = true := by decide +kernel

private theorem partPear740k39_39_10 : entry policyPear740k39 39 43 41561 37003 5 0 = true := by decide +kernel

private theorem partPear740k39_39_11 : entry policyPear740k39 39 43 37003 32493 5 0 = true := by decide +kernel

private theorem partPear740k39_39_12 : entry policyPear740k39 39 43 32493 27803 5 0 = true := by decide +kernel

private theorem partPear740k39_39_13 : entry policyPear740k39 39 43 27803 23771 5 0 = true := by decide +kernel

private theorem partPear740k39_39_14 : entry policyPear740k39 39 43 23771 20218 5 0 = true := by decide +kernel

private theorem partPear740k39_39_15 : entry policyPear740k39 39 43 20218 17243 4 0 = true := by decide +kernel

private theorem partPear740k39_39_16 : entry policyPear740k39 39 43 17243 12727 4 0 = true := by decide +kernel

private theorem partPear740k39_39_17 : entry policyPear740k39 39 43 12727 7479 4 0 = true := by decide +kernel

private theorem partPear740k39_39_18 : entry policyPear740k39 39 43 7479 2328 3 0 = true := by decide +kernel

private theorem partPear740k39_39_19 : entry policyPear740k39 39 43 2328 0 2 0 = true := by decide +kernel

theorem cPear740k39_39 : Covers policyPear740k39 39 43 :=
  ChainAt.cons partPear740k39_39_0 (ChainAt.cons partPear740k39_39_1 (ChainAt.cons partPear740k39_39_2 (ChainAt.cons partPear740k39_39_3 (ChainAt.cons partPear740k39_39_4 (ChainAt.cons partPear740k39_39_5 (ChainAt.cons partPear740k39_39_6 (ChainAt.cons partPear740k39_39_7 (ChainAt.cons partPear740k39_39_8 (ChainAt.cons partPear740k39_39_9 (ChainAt.cons partPear740k39_39_10 (ChainAt.cons partPear740k39_39_11 (ChainAt.cons partPear740k39_39_12 (ChainAt.cons partPear740k39_39_13 (ChainAt.cons partPear740k39_39_14 (ChainAt.cons partPear740k39_39_15 (ChainAt.cons partPear740k39_39_16 (ChainAt.cons partPear740k39_39_17 (ChainAt.cons partPear740k39_39_18 (ChainAt.endAt partPear740k39_39_19)))))))))))))))))))

theorem cPear740k39_44 : Covers policyPear740k39 44 46 := by
  refine ⟨[(187452,2,0),
    (146489,3,0),
    (109390,4,0),
    (79781,4,0),
    (60283,4,0),
    (46560,4,0),
    (37166,4,0),
    (28437,4,0),
    (21530,4,0),
    (14441,4,0),
    (6795,4,0),
    (0,3,0)],?_⟩
  decide +kernel

theorem tablePear740k39 : Table policyPear740k39 39 46 := by
  intro h hh hm
  by_cases h39 : h ≤ 43
  · exact ⟨_,_,by omega,h39,cPear740k39_39⟩
  exact ⟨_,_,by omega,by omega,cPear740k39_44⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
