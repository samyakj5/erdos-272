module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b7n500k26 : Mid.Policy := ⟨500, 574, 26, 8, 16226, 92006, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b7n500k26_26 : Covers policyFir7b7n500k26 26 26 := by
  refine ⟨[(31994,1,2),
    (29619,2,4),
    (21642,2,6),
    (15627,2,9),
    (12075,3,9),
    (5891,3,14),
    (462,3,21),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableFir7b7n500k26 : Table policyFir7b7n500k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b7n500k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
