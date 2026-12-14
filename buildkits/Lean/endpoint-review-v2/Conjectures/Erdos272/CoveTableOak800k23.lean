module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 800 through 849 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak800k23 : Mid.Policy := ⟨800, 849, 3, 2, 9443, 94700, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cOak800k23_23 : Covers policyOak800k23 23 23 := by
  refine ⟨[(179050,1,1),
    (110552,2,1),
    (78214,3,1),
    (58570,3,998),
    (42597,4,998),
    (35649,4,998),
    (28682,5,998),
    (23899,5,998),
    (18209,4,0),
    (6551,4,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableOak800k23 : Table policyOak800k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak800k23_23⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
