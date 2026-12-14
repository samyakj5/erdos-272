module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 800 through 849 with witness sizes from 40 to 47. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak800k40 : Mid.Policy := ⟨800, 849, 3, 2, 13011, 94700, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cOak800k40_40 : Covers policyOak800k40 40 46 := by
  refine ⟨[(153061,3,0),
    (114065,4,0),
    (83300,4,0),
    (58642,4,0),
    (40018,4,0),
    (24354,4,0),
    (13045,3,0),
    (5712,2,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem cOak800k40_47 : Covers policyOak800k40 47 47 := by
  refine ⟨[(164321,2,0),
    (111449,3,0),
    (74263,3,0),
    (47224,3,0),
    (26947,3,0),
    (8826,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableOak800k40 : Table policyOak800k40 40 47 := by
  intro h hh hm
  by_cases h40 : h ≤ 46
  · exact ⟨_,_,by omega,h40,cOak800k40_40⟩
  exact ⟨_,_,by omega,by omega,cOak800k40_47⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
