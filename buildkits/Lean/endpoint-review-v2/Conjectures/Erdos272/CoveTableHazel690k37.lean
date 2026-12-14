module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 739 with witness sizes from 37 to 42. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyHazel690k37 : Mid.Policy := ⟨690, 739, 8, 5, 14282, 95000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cHazel690k37_37 : Covers policyHazel690k37 37 42 := by
  refine ⟨[(164505,3,0),
    (131759,4,0),
    (113373,4,0),
    (92211,4,0),
    (73582,4,0),
    (59307,4,0),
    (47752,4,0),
    (37354,4,0),
    (27241,4,0),
    (17121,4,0),
    (7620,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableHazel690k37 : Table policyHazel690k37 37 42 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cHazel690k37_37⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
