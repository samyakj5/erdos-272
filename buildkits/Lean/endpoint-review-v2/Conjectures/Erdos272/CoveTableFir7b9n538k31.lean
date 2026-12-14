module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 538 through 574 with witness sizes from 31 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b9n538k31 : Mid.Policy := ⟨538, 574, 31, 10, 16075, 91804, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b9n538k31_31 : Covers policyFir7b9n538k31 31 31 := by
  refine ⟨[(84777,1,1),
    (49114,2,998),
    (32826,3,998),
    (22016,4,998),
    (17093,4,998),
    (12181,4,0),
    (6943,3,0),
    (2454,2,0),
    (370,1,1),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableFir7b9n538k31 : Table policyFir7b9n538k31 31 31 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b9n538k31_31⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
