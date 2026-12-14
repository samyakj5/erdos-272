module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 537 with witness sizes from 33 to 33. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b8n500k33 : Mid.Policy := ⟨500, 537, 33, 9, 17765, 86906, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b8n500k33_33 : Covers policyFir7b8n500k33 33 33 := by
  refine ⟨[(71094,1,1),
    (42415,2,998),
    (28402,3,998),
    (21543,4,998),
    (16024,4,998),
    (13341,4,998),
    (10887,5,998),
    (8444,4,0),
    (5689,3,0),
    (1179,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableFir7b8n500k33 : Table policyFir7b8n500k33 33 33 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b8n500k33_33⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
