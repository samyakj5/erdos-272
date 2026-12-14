module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 537 with witness sizes from 33 to 33. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir9b9n500k33 : Mid.Policy := ⟨500, 537, 33, 10, 17765, 89861, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir9b9n500k33_33 : Covers policyFir9b9n500k33 33 33 := by
  refine ⟨[(98139,1,1),
    (59339,2,998),
    (42477,3,998),
    (32022,4,998),
    (28425,4,998),
    (26308,5,998),
    (25468,5,998),
    (25051,5,998),
    (24338,4,0),
    (23603,4,0),
    (21863,4,0),
    (19974,4,0),
    (16796,4,0),
    (12983,4,0),
    (9545,3,0),
    (4461,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableFir9b9n500k33 : Table policyFir9b9n500k33 33 33 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir9b9n500k33_33⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
