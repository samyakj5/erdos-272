module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 740 through 799 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak740k22 : Mid.Policy := ⟨740, 799, 8, 5, 9943, 94500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cOak740k22_22 : Covers policyOak740k22 22 22 := by
  refine ⟨[(129825,1,1),
    (86609,2,1),
    (62980,2,998),
    (40438,3,998),
    (25834,4,998),
    (16405,4,998),
    (8108,4,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableOak740k22 : Table policyOak740k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak740k22_22⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
