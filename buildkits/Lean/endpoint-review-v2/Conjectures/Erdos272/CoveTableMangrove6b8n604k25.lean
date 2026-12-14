module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 604 through 631 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b8n604k25 : Mid.Policy := ⟨604, 631, 25, 9, 12980, 89662, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b8n604k25_25 : Covers policyMangrove6b8n604k25 25 25 := by
  refine ⟨[(32855,1,2),
    (27255,2,4),
    (18295,2,6),
    (15175,3,6),
    (6961,3,9),
    (0,3,14)],?_⟩
  decide +kernel

theorem tableMangrove6b8n604k25 : Table policyMangrove6b8n604k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b8n604k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
