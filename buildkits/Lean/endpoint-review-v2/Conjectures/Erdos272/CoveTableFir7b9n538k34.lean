module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 538 through 574 with witness sizes from 34 to 34. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b9n538k34 : Mid.Policy := ⟨538, 574, 34, 10, 16643, 88987, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b9n538k34_34 : Covers policyFir7b9n538k34 34 34 := by
  refine ⟨[(89973,1,1),
    (53113,2,998),
    (37109,3,998),
    (26827,4,998),
    (22291,5,998),
    (19645,4,0),
    (15861,4,0),
    (11312,4,0),
    (6946,3,0),
    (183,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableFir7b9n538k34 : Table policyFir7b9n538k34 34 34 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b9n538k34_34⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
