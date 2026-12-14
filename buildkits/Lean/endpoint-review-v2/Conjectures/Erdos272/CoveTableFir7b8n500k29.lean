module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 29 to 29. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b8n500k29 : Mid.Policy := ⟨500, 574, 29, 9, 17089, 92372, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b8n500k29_29 : Covers policyFir7b8n500k29 29 29 := by
  refine ⟨[(63628,1,1),
    (37618,2,998),
    (30414,2,998),
    (20628,3,998),
    (14511,4,998),
    (8046,4,998),
    (4203,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableFir7b8n500k29 : Table policyFir7b8n500k29 29 29 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b8n500k29_29⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
