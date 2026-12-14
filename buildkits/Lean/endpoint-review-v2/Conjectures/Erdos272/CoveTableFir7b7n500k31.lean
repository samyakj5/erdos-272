module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 537 with witness sizes from 31 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b7n500k31 : Mid.Policy := ⟨500, 537, 31, 8, 17271, 90631, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b7n500k31_31 : Covers policyFir7b7n500k31 31 31 := by
  refine ⟨[(41369,1,2),
    (34357,2,4),
    (27436,2,6),
    (20472,3,9),
    (14495,3,14),
    (10430,3,21),
    (5824,4,32),
    (3752,3,32),
    (611,2,32),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableFir7b7n500k31 : Table policyFir7b7n500k31 31 31 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b7n500k31_31⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
