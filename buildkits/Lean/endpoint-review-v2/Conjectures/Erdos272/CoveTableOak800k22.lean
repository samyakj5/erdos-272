module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 800 through 849 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak800k22 : Mid.Policy := ⟨800, 849, 3, 2, 9147, 94700, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cOak800k22_22 : Covers policyOak800k22 22 22 := by
  refine ⟨[(144050,1,1),
    (92417,2,1),
    (69453,2,998),
    (44384,3,998),
    (28092,4,998),
    (18454,4,998),
    (10168,4,0),
    (4439,2,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableOak800k22 : Table policyOak800k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak800k22_22⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
