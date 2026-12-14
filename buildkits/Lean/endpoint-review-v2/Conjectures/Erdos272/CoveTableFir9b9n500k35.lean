module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 518 with witness sizes from 35 to 35. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir9b9n500k35 : Mid.Policy := ⟨500, 518, 35, 10, 17961, 86152, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir9b9n500k35_35 : Covers policyFir9b9n500k35 35 35 := by
  refine ⟨[(101848,1,1),
    (61658,2,998),
    (45122,3,998),
    (34317,4,998),
    (31021,4,998),
    (28799,5,998),
    (27941,4,0),
    (26221,4,0),
    (23666,4,0),
    (20229,4,0),
    (16551,4,0),
    (12540,4,0),
    (7931,4,0),
    (3029,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableFir9b9n500k35 : Table policyFir9b9n500k35 35 35 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir9b9n500k35_35⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
