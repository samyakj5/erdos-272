module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 39 to 39. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b24n632k39 : Mid.Policy := ⟨632, 689, 39, 25, 15242, 88842, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b24n632k39_39 : Covers policyMangrove6b24n632k39 39 39 := by
  refine ⟨[(197678,2,0),
    (156320,3,0),
    (122755,4,0),
    (98721,4,0),
    (77983,4,0),
    (62891,4,0),
    (51543,4,0),
    (42535,4,0),
    (34229,4,0),
    (26604,4,0),
    (19858,4,0),
    (11139,4,0),
    (3291,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMangrove6b24n632k39 : Table policyMangrove6b24n632k39 39 39 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b24n632k39_39⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
