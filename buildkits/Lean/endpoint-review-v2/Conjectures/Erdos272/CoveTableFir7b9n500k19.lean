module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b9n500k19 : Mid.Policy := ⟨500, 574, 19, 10, 13823, 91209, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b9n500k19_19 : Covers policyFir7b9n500k19 19 19 := by
  refine ⟨[(74791,1,1),
    (47692,2,998),
    (39498,2,998),
    (31112,3,998),
    (26604,3,998),
    (23018,3,998),
    (19860,3,998),
    (16687,3,998),
    (12727,4,998),
    (9359,4,998),
    (4198,4,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableFir7b9n500k19 : Table policyFir7b9n500k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b9n500k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
