module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b8n575k14 : Mid.Policy := ⟨575, 631, 14, 9, 9684, 88554, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b8n575k14_14 : Covers policyMangrove6b8n575k14 14 14 := by
  refine ⟨[(21012,1,2),
    (18493,2,9),
    (12563,2,14),
    (8949,2,14),
    (1599,2,21),
    (0,2,21)],?_⟩
  decide +kernel

theorem tableMangrove6b8n575k14 : Table policyMangrove6b8n575k14 14 14 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b8n575k14_14⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
