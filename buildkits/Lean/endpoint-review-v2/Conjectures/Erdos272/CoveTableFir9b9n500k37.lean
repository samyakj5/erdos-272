module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 518 with witness sizes from 37 to 37. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir9b9n500k37 : Mid.Policy := ⟨500, 518, 37, 10, 18360, 82459, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir9b9n500k37_37 : Covers policyFir9b9n500k37 37 37 := by
  refine ⟨[(105541,1,1),
    (64901,2,998),
    (48096,3,998),
    (37773,4,998),
    (33600,5,998),
    (32210,5,998),
    (31243,5,0),
    (30427,5,0),
    (29786,5,0),
    (28707,4,0),
    (27780,4,0),
    (26031,4,0),
    (23447,4,0),
    (20963,4,0),
    (18428,4,0),
    (15933,4,0),
    (13331,4,0),
    (10544,4,0),
    (7353,4,0),
    (4241,3,0),
    (0,3,0)],?_⟩
  decide +kernel

theorem tableFir9b9n500k37 : Table policyFir9b9n500k37 37 37 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir9b9n500k37_37⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
