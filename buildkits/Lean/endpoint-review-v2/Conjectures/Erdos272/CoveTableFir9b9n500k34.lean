module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 518 with witness sizes from 34 to 34. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir9b9n500k34 : Mid.Policy := ⟨500, 518, 34, 10, 17661, 88004, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir9b9n500k34_34 : Covers policyFir9b9n500k34 34 34 := by
  refine ⟨[(99996,1,1),
    (60626,2,998),
    (43517,3,998),
    (32781,4,998),
    (28271,5,998),
    (26529,5,998),
    (24567,4,0),
    (21717,4,0),
    (17810,4,0),
    (13344,4,0),
    (9647,3,0),
    (4482,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableFir9b9n500k34 : Table policyFir9b9n500k34 34 34 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir9b9n500k34_34⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
