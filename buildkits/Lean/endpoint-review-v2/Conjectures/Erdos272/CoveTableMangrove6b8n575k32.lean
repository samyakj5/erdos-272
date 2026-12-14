module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 32 to 32. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b8n575k32 : Mid.Policy := ⟨575, 631, 32, 9, 15396, 89988, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b8n575k32_32 : Covers policyMangrove6b8n575k32 32 32 := by
  refine ⟨[(50883,1,2),
    (37335,2,4),
    (34201,3,4),
    (26000,3,6),
    (19310,3,9),
    (13712,3,14),
    (7223,4,21),
    (3341,3,21),
    (0,2,14)],?_⟩
  decide +kernel

theorem tableMangrove6b8n575k32 : Table policyMangrove6b8n575k32 32 32 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b8n575k32_32⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
