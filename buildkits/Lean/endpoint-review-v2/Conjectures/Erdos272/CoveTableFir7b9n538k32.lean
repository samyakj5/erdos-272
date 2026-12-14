module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 538 through 574 with witness sizes from 32 to 32. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b9n538k32 : Mid.Policy := ⟨538, 574, 32, 10, 16233, 91928, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b9n538k32_32 : Covers policyFir7b9n538k32 32 32 := by
  refine ⟨[(86512,1,1),
    (50330,2,998),
    (34185,3,998),
    (23550,4,998),
    (19705,4,998),
    (16404,4,0),
    (11314,4,0),
    (5900,3,0),
    (518,2,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableFir7b9n538k32 : Table policyFir7b9n538k32 32 32 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b9n538k32_32⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
