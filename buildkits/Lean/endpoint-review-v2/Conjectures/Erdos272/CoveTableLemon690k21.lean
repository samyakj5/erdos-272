module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 739 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyLemon690k21 : Mid.Policy := ⟨690, 739, 17, 10, 10455, 88000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cLemon690k21_21 : Covers policyLemon690k21 21 21 := by
  refine ⟨[(117798,1,1),
    (78372,2,1),
    (60187,2,998),
    (42264,3,998),
    (35213,3,998),
    (27086,4,998),
    (21334,4,998),
    (17364,4,998),
    (13551,4,998),
    (8867,5,998),
    (0,3,0)],?_⟩
  decide +kernel

theorem tableLemon690k21 : Table policyLemon690k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cLemon690k21_21⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
