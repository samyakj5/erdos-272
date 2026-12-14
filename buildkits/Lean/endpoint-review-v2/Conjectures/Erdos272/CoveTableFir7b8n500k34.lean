module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 518 with witness sizes from 34 to 34. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b8n500k34 : Mid.Policy := ⟨500, 518, 34, 9, 17661, 85049, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b8n500k34_34 : Covers policyFir7b8n500k34 34 34 := by
  refine ⟨[(72951,1,1),
    (43877,2,998),
    (29595,3,998),
    (22731,4,998),
    (17356,4,998),
    (13822,5,998),
    (11727,4,0),
    (9172,4,0),
    (6708,3,0),
    (3012,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableFir7b8n500k34 : Table policyFir7b8n500k34 34 34 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b8n500k34_34⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
