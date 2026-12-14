module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 538 through 574 with witness sizes from 33 to 33. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b9n538k33 : Mid.Policy := ⟨538, 574, 33, 10, 16537, 90716, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b9n538k33_33 : Covers policyFir7b9n538k33 33 33 := by
  refine ⟨[(88244,1,1),
    (51854,2,998),
    (35809,3,998),
    (25337,4,998),
    (21644,4,998),
    (18499,4,998),
    (14269,4,0),
    (8956,4,0),
    (2814,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableFir7b9n538k33 : Table policyFir7b9n538k33 33 33 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b9n538k33_33⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
