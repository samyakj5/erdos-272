module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 740 through 799 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak740k21 : Mid.Policy := ⟨740, 799, 8, 5, 9797, 94500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cOak740k21_21 : Covers policyOak740k21 21 21 := by
  refine ⟨[(128474,1,1),
    (88501,2,1),
    (63708,2,998),
    (41099,3,998),
    (26778,4,998),
    (17522,4,998),
    (10236,4,998),
    (0,3,0)],?_⟩
  decide +kernel

theorem tableOak740k21 : Table policyOak740k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak740k21_21⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
