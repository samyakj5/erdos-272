module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 610 through 631 with witness sizes from 39 to 39. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b24n610k39 : Mid.Policy := ⟨610, 631, 39, 25, 15531, 86818, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b24n610k39_39 : Covers policyMangrove6b24n610k39 39 39 := by
  refine ⟨[(190217,2,0),
    (151177,3,0),
    (116715,4,0),
    (89675,4,0),
    (69498,4,0),
    (55266,4,0),
    (44679,4,0),
    (34888,4,0),
    (27110,4,0),
    (20662,4,0),
    (12313,4,0),
    (5531,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMangrove6b24n610k39 : Table policyMangrove6b24n610k39 39 39 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b24n610k39_39⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
