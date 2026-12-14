module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 518 with witness sizes from 37 to 37. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b7n500k37 : Mid.Policy := ⟨500, 518, 37, 8, 18360, 79503, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b7n500k37_37 : Covers policyFir7b7n500k37 37 37 := by
  refine ⟨[(52497,1,1),
    (30560,2,998),
    (21425,3,998),
    (13368,4,998),
    (10145,4,998),
    (7744,5,998),
    (6563,5,998),
    (5609,4,0),
    (4699,3,0),
    (3325,3,0),
    (1138,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableFir7b7n500k37 : Table policyFir7b7n500k37 37 37 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b7n500k37_37⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
