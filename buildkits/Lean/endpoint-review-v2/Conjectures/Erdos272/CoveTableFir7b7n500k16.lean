module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b7n500k16 : Mid.Policy := ⟨500, 574, 16, 8, 12343, 90926, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b7n500k16_16 : Covers policyFir7b7n500k16 16 16 := by
  refine ⟨[(13074,1,2),
    (7432,2,9),
    (5240,2,9),
    (0,2,14)],?_⟩
  decide +kernel

theorem tableFir7b7n500k16 : Table policyFir7b7n500k16 16 16 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b7n500k16_16⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
