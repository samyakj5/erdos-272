module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir8b9n500k26 : Mid.Policy := ⟨500, 574, 26, 10, 16226, 93515, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir8b9n500k26_26 : Covers policyFir8b9n500k26 26 26 := by
  refine ⟨[(86485,1,1),
    (53341,2,998),
    (38186,3,998),
    (31740,3,998),
    (27001,3,998),
    (21512,4,998),
    (18670,4,998),
    (17147,4,998),
    (15394,4,998),
    (13329,4,998),
    (10886,4,998),
    (7859,3,0),
    (1393,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableFir8b9n500k26 : Table policyFir8b9n500k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir8b9n500k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
