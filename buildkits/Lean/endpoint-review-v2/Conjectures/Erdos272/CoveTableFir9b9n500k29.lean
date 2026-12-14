module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 29 to 29. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir9b9n500k29 : Mid.Policy := ⟨500, 574, 29, 10, 17089, 95327, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir9b9n500k29_29 : Covers policyFir9b9n500k29 29 29 := by
  refine ⟨[(90673,1,1),
    (55329,2,998),
    (39706,3,998),
    (32937,3,998),
    (25680,4,998),
    (22398,4,998),
    (20982,4,998),
    (19850,5,998),
    (18516,5,998),
    (17254,4,998),
    (16092,5,998),
    (13885,4,0),
    (10513,4,0),
    (5851,3,0),
    (390,2,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableFir9b9n500k29 : Table policyFir9b9n500k29 29 29 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir9b9n500k29_29⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
