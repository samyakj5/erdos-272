module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b9n500k23 : Mid.Policy := ⟨500, 574, 23, 10, 15379, 91641, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b9n500k23_23 : Covers policyFir7b9n500k23 23 23 := by
  refine ⟨[(82359,1,1),
    (51683,2,998),
    (43610,2,998),
    (34127,3,998),
    (29170,3,998),
    (25942,3,998),
    (21552,4,998),
    (17747,4,998),
    (15325,4,998),
    (12836,4,998),
    (10051,4,998),
    (6711,4,998),
    (650,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableFir7b9n500k23 : Table policyFir7b9n500k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b9n500k23_23⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
