module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 850 through 899 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak850k22 : Mid.Policy := ⟨850, 899, 7, 5, 8600, 94400, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cOak850k22_22 : Covers policyOak850k22 22 22 := by
  refine ⟨[(162072,1,1),
    (101315,2,1),
    (79266,2,998),
    (52173,3,998),
    (34218,4,998),
    (25460,4,998),
    (16480,5,998),
    (5062,4,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableOak850k22 : Table policyOak850k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak850k22_22⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
