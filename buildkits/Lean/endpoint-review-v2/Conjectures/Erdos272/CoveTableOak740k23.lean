module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 740 through 799 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak740k23 : Mid.Policy := ⟨740, 799, 8, 5, 10263, 94500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cOak740k23_23 : Covers policyOak740k23 23 23 := by
  refine ⟨[(164961,1,1),
    (105529,2,1),
    (84581,2,998),
    (59020,3,998),
    (43036,4,998),
    (35777,4,998),
    (29281,5,998),
    (25199,5,998),
    (21249,5,998),
    (15642,4,0),
    (7281,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableOak740k23 : Table policyOak740k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak740k23_23⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
