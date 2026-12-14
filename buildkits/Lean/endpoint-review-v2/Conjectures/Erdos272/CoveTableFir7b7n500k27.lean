module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b7n500k27 : Mid.Policy := ⟨500, 574, 27, 8, 16609, 92129, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b7n500k27_27 : Covers policyFir7b7n500k27 27 27 := by
  refine ⟨[(33871,1,2),
    (30401,2,4),
    (22628,2,6),
    (16957,2,9),
    (13317,3,9),
    (7356,3,14),
    (2307,3,21),
    (1189,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableFir7b7n500k27 : Table policyFir7b7n500k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b7n500k27_27⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
