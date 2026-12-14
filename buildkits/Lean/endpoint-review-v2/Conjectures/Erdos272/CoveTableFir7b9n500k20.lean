module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b9n500k20 : Mid.Policy := ⟨500, 574, 20, 10, 14134, 91311, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b9n500k20_20 : Covers policyFir7b9n500k20 20 20 := by
  refine ⟨[(76689,1,1),
    (48562,2,998),
    (40187,2,998),
    (31563,3,998),
    (25927,3,998),
    (23315,3,998),
    (20680,3,998),
    (17846,3,998),
    (13816,4,998),
    (10639,4,998),
    (5964,4,998),
    (339,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableFir7b9n500k20 : Table policyFir7b9n500k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b9n500k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
