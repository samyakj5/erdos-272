module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 538 through 574 with witness sizes from 37 to 37. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b9n538k37 : Mid.Policy := ⟨538, 574, 37, 10, 17301, 83821, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b9n538k37_37 : Covers policyFir7b9n538k37 37 37 := by
  refine ⟨[(95139,1,1),
    (57517,2,998),
    (41749,3,998),
    (31644,4,998),
    (27269,5,998),
    (25770,5,998),
    (24588,5,998),
    (22920,4,0),
    (20388,4,0),
    (17714,4,0),
    (14851,4,0),
    (11708,4,0),
    (8161,4,0),
    (4691,3,0),
    (0,3,0)],?_⟩
  decide +kernel

theorem tableFir7b9n538k37 : Table policyFir7b9n538k37 37 37 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b9n538k37_37⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
