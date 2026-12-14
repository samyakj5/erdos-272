module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 646 through 689 with witness sizes from 41 to 41. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b25n646k41 : Mid.Policy := ⟨646, 689, 41, 26, 15104, 87248, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b25n646k41_41 : Covers policyMangrove6b25n646k41 41 41 := by
  refine ⟨[(185984,2,0),
    (146818,3,0),
    (110359,4,0),
    (81658,4,0),
    (61286,4,0),
    (46491,4,0),
    (34830,4,0),
    (25126,4,0),
    (16459,4,0),
    (9266,3,0),
    (400,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableMangrove6b25n646k41 : Table policyMangrove6b25n646k41 41 41 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b25n646k41_41⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
