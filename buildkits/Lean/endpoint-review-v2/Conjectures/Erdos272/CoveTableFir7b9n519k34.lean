module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 519 through 537 with witness sizes from 34 to 34. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b9n519k34 : Mid.Policy := ⟨519, 537, 34, 10, 17039, 87165, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b9n519k34_34 : Covers policyFir7b9n519k34 34 34 := by
  refine ⟨[(96150,1,1),
    (57545,2,998),
    (41391,3,998),
    (31003,4,998),
    (27688,4,998),
    (25400,5,998),
    (23763,5,998),
    (21699,4,0),
    (18596,4,0),
    (15108,4,0),
    (11039,4,0),
    (7471,3,0),
    (2145,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableFir7b9n519k34 : Table policyFir7b9n519k34 34 34 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b9n519k34_34⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
