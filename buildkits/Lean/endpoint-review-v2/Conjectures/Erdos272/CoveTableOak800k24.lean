module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 800 through 849 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak800k24 : Mid.Policy := ⟨800, 849, 3, 2, 9587, 94700, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cOak800k24_24 : Covers policyOak800k24 24 24 := by
  refine ⟨[(180300,1,1),
    (109404,2,1),
    (67952,3,998),
    (45676,4,998),
    (36568,4,998),
    (28078,5,998),
    (22649,4,0),
    (13227,4,0),
    (0,3,0)],?_⟩
  decide +kernel

theorem tableOak800k24 : Table policyOak800k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak800k24_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
