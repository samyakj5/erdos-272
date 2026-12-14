module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 519 through 537 with witness sizes from 37 to 37. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir8b9n519k37 : Mid.Policy := ⟨519, 537, 37, 10, 17723, 83278, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir8b9n519k37_37 : Covers policyFir8b9n519k37 37 37 := by
  refine ⟨[(100037,1,1),
    (60574,2,998),
    (44279,3,998),
    (34057,4,998),
    (29809,5,998),
    (28270,5,0),
    (26636,4,0),
    (24246,4,0),
    (21064,4,0),
    (17856,4,0),
    (14566,4,0),
    (11135,4,0),
    (7245,4,0),
    (3343,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableFir8b9n519k37 : Table policyFir8b9n519k37 37 37 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir8b9n519k37_37⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
