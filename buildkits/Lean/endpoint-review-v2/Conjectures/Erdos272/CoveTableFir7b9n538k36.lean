module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 538 through 574 with witness sizes from 36 to 36. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b9n538k36 : Mid.Policy := ⟨538, 574, 36, 10, 17012, 85539, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b9n538k36_36 : Covers policyFir7b9n538k36 36 36 := by
  refine ⟨[(93421,1,1),
    (55791,2,998),
    (40126,3,998),
    (29928,4,998),
    (26788,4,998),
    (24481,5,998),
    (22345,4,0),
    (19273,4,0),
    (15900,4,0),
    (12164,4,0),
    (7821,4,0),
    (3264,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableFir7b9n538k36 : Table policyFir7b9n538k36 36 36 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b9n538k36_36⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
