module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 519 through 537 with witness sizes from 37 to 37. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b7n519k37 : Mid.Policy := ⟨519, 537, 37, 8, 17723, 81815, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b7n519k37_37 : Covers policyFir7b7n519k37 37 37 := by
  refine ⟨[(47550,1,1),
    (25920,2,998),
    (14187,3,998),
    (7272,4,998),
    (4841,3,0),
    (1157,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableFir7b7n519k37 : Table policyFir7b7n519k37 37 37 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b7n519k37_37⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
