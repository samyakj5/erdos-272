module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 30 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b8n500k30 : Mid.Policy := ⟨500, 574, 30, 9, 17256, 92499, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b8n500k30_30 : Covers policyFir7b8n500k30 30 30 := by
  refine ⟨[(65501,1,1),
    (39393,2,998),
    (32317,2,998),
    (22700,3,998),
    (16654,4,998),
    (10740,4,998),
    (7086,4,998),
    (2878,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableFir7b8n500k30 : Table policyFir7b8n500k30 30 30 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b8n500k30_30⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
