module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 537 with witness sizes from 32 to 32. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b8n500k32 : Mid.Policy := ⟨500, 537, 32, 9, 17436, 88766, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b8n500k32_32 : Covers policyFir7b8n500k32 32 32 := by
  refine ⟨[(69234,1,1),
    (40955,2,998),
    (26722,3,998),
    (19638,4,998),
    (13765,4,998),
    (9768,5,998),
    (7022,3,0),
    (2453,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableFir7b8n500k32 : Table policyFir7b8n500k32 32 32 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b8n500k32_32⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
