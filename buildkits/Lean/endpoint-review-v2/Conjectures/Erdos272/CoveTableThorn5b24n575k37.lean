module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 578 with witness sizes from 37 to 37. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyThorn5b24n575k37 : Mid.Policy := ⟨575, 578, 37, 25, 15922, 84719, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cThorn5b24n575k37_37 : Covers policyThorn5b24n575k37 37 37 := by
  refine ⟨[(195951,2,0),
    (156249,3,0),
    (124551,4,0),
    (101979,4,0),
    (82623,4,0),
    (69044,4,0),
    (59313,4,0),
    (51736,4,0),
    (45550,4,0),
    (39382,4,0),
    (34394,4,0),
    (30272,4,0),
    (26848,4,0),
    (23131,4,0),
    (18024,4,0),
    (12743,4,0),
    (7052,4,0),
    (1177,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableThorn5b24n575k37 : Table policyThorn5b24n575k37 37 37 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cThorn5b24n575k37_37⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
