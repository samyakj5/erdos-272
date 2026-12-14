module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 589 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove7b11n575k25 : Mid.Policy := ⟨575, 589, 25, 12, 13504, 90717, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove7b11n575k25_25 : Covers policyMangrove7b11n575k25 25 25 := by
  refine ⟨[(126676,1,1),
    (86550,2,1),
    (67618,2,998),
    (49145,3,998),
    (38426,4,998),
    (32632,4,998),
    (29516,4,998),
    (26243,5,998),
    (23815,5,998),
    (22555,5,998),
    (21339,4,0),
    (19525,4,0),
    (16837,4,0),
    (12697,4,0),
    (4890,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMangrove7b11n575k25 : Table policyMangrove7b11n575k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove7b11n575k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
