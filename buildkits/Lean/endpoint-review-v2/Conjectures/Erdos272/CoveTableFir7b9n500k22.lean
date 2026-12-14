module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b9n500k22 : Mid.Policy := ⟨500, 574, 22, 10, 14918, 91527, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b9n500k22_22 : Covers policyFir7b9n500k22 22 22 := by
  refine ⟨[(80473,1,1),
    (50059,2,998),
    (42034,2,998),
    (32656,3,998),
    (27657,3,998),
    (24234,3,998),
    (21295,3,998),
    (17062,4,998),
    (14155,4,998),
    (11185,4,998),
    (6768,4,998),
    (1149,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableFir7b9n500k22 : Table policyFir7b9n500k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b9n500k22_22⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
