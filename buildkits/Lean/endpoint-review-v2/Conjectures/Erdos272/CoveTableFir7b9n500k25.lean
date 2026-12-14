module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b9n500k25 : Mid.Policy := ⟨500, 574, 25, 10, 16113, 91881, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b9n500k25_25 : Covers policyFir7b9n500k25 25 25 := by
  refine ⟨[(86119,1,1),
    (53776,2,998),
    (46057,2,998),
    (36379,3,998),
    (31678,3,998),
    (26671,4,998),
    (22158,4,998),
    (19686,4,998),
    (18331,4,998),
    (17499,4,998),
    (17090,4,998),
    (15897,4,998),
    (15138,4,998),
    (13686,4,998),
    (11643,4,998),
    (9389,5,998),
    (6630,3,0),
    (203,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableFir7b9n500k25 : Table policyFir7b9n500k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b9n500k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
