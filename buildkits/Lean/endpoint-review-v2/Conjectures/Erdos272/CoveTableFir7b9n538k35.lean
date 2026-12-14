module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 538 through 574 with witness sizes from 35 to 35. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b9n538k35 : Mid.Policy := ⟨538, 574, 35, 10, 16922, 87261, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b9n538k35_35 : Covers policyFir7b9n538k35 35 35 := by
  refine ⟨[(91699,1,1),
    (54291,2,998),
    (38517,3,998),
    (28324,4,998),
    (25001,4,998),
    (22073,5,998),
    (18760,4,0),
    (15016,4,0),
    (10698,4,0),
    (6752,3,0),
    (775,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableFir7b9n538k35 : Table policyFir7b9n538k35 35 35 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b9n538k35_35⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
