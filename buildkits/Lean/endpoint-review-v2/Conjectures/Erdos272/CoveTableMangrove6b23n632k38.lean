module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b23n632k38 : Mid.Policy := ⟨632, 689, 38, 24, 15020, 90322, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b23n632k38_38 : Covers policyMangrove6b23n632k38 38 38 := by
  refine ⟨[(160260,3,0),
    (128178,4,0),
    (110940,4,0),
    (90112,4,0),
    (73224,4,0),
    (60494,4,0),
    (50416,4,0),
    (42108,4,0),
    (34082,4,0),
    (26445,4,0),
    (19517,4,0),
    (13475,3,0),
    (5779,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMangrove6b23n632k38 : Table policyMangrove6b23n632k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b23n632k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
