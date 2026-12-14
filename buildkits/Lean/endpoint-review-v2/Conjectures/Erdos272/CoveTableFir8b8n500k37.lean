module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 518 with witness sizes from 37 to 37. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir8b8n500k37 : Mid.Policy := ⟨500, 518, 37, 9, 18360, 81017, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir8b8n500k37_37 : Covers policyFir8b8n500k37 37 37 := by
  refine ⟨[(76983,1,1),
    (47197,2,998),
    (33082,3,998),
    (26415,4,998),
    (22412,4,998),
    (19773,4,998),
    (17542,5,998),
    (16443,4,0),
    (15352,4,0),
    (14198,4,0),
    (12968,4,0),
    (11588,4,0),
    (10025,4,0),
    (8203,4,0),
    (6080,4,0),
    (3855,3,0),
    (514,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableFir8b8n500k37 : Table policyFir8b8n500k37 37 37 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir8b8n500k37_37⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
