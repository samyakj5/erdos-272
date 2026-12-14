module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b7n500k15 : Mid.Policy := ⟨500, 574, 15, 8, 12051, 90840, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b7n500k15_15 : Covers policyFir7b7n500k15 15 15 := by
  refine ⟨[(11160,1,2),
    (7311,2,9),
    (18,2,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableFir7b7n500k15 : Table policyFir7b7n500k15 15 15 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b7n500k15_15⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
