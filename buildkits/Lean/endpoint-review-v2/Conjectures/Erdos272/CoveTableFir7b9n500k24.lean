module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b9n500k24 : Mid.Policy := ⟨500, 574, 24, 10, 15615, 91759, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b9n500k24_24 : Covers policyFir7b9n500k24 24 24 := by
  refine ⟨[(84241,1,1),
    (52709,2,998),
    (44831,2,998),
    (35164,3,998),
    (30325,3,998),
    (25316,4,998),
    (20652,4,998),
    (17907,4,998),
    (16236,4,998),
    (14266,4,998),
    (12006,4,998),
    (9262,4,998),
    (6512,3,0),
    (0,3,0)],?_⟩
  decide +kernel

theorem tableFir7b9n500k24 : Table policyFir7b9n500k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b9n500k24_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
