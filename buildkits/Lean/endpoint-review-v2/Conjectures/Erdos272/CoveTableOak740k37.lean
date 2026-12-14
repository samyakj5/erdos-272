module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 740 through 799 with witness sizes from 37 to 42. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak740k37 : Mid.Policy := ⟨740, 799, 8, 5, 13402, 94500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cOak740k37_37 : Covers policyOak740k37 37 42 := by
  refine ⟨[(166792,3,0),
    (133808,4,0),
    (108611,5,0),
    (85617,4,0),
    (67665,4,0),
    (53327,4,0),
    (41295,4,0),
    (29950,4,0),
    (17680,4,0),
    (6506,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableOak740k37 : Table policyOak740k37 37 42 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak740k37_37⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
