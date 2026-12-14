module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 739 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyHazel690k22 : Mid.Policy := ⟨690, 739, 8, 5, 10613, 95000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cHazel690k22_22 : Covers policyHazel690k22 22 22 := by
  refine ⟨[(145581,1,1),
    (96334,2,1),
    (74194,2,998),
    (51404,3,998),
    (37696,4,998),
    (30095,4,998),
    (25692,4,998),
    (20916,5,998),
    (16081,5,998),
    (7513,4,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableHazel690k22 : Table policyHazel690k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cHazel690k22_22⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
