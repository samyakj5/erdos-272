module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 740 through 799 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak740k24 : Mid.Policy := ⟨740, 799, 8, 5, 10420, 94500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cOak740k24_24 : Covers policyOak740k24 24 24 := by
  refine ⟨[(166312,1,1),
    (104538,2,1),
    (84253,2,998),
    (58347,3,998),
    (42099,4,998),
    (34666,4,998),
    (27888,5,998),
    (23216,5,998),
    (17117,4,0),
    (8465,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableOak740k24 : Table policyOak740k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak740k24_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
