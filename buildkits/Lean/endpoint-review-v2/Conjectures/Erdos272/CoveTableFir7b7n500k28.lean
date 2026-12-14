module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 28 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b7n500k28 : Mid.Policy := ⟨500, 574, 28, 8, 16721, 92248, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b7n500k28_28 : Covers policyFir7b7n500k28 28 28 := by
  refine ⟨[(35752,1,2),
    (31288,2,4),
    (23740,2,6),
    (18441,2,9),
    (14716,3,9),
    (8891,3,14),
    (4188,3,21),
    (734,2,32),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableFir7b7n500k28 : Table policyFir7b7n500k28 28 28 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b7n500k28_28⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
