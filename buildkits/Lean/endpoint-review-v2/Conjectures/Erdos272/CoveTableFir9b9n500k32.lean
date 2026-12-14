module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 537 with witness sizes from 32 to 32. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir9b9n500k32 : Mid.Policy := ⟨500, 537, 32, 10, 17436, 91721, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir9b9n500k32_32 : Covers policyFir9b9n500k32 32 32 := by
  refine ⟨[(96279,1,1),
    (58138,2,998),
    (41026,3,998),
    (34566,3,998),
    (28177,4,998),
    (24960,5,998),
    (23553,5,998),
    (22194,5,998),
    (20111,4,0),
    (16709,4,0),
    (12520,4,0),
    (8312,3,0),
    (1690,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableFir9b9n500k32 : Table policyFir9b9n500k32 32 32 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir9b9n500k32_32⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
