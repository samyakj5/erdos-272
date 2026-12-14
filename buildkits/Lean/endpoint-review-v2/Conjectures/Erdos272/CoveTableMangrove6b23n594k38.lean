module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 594 through 631 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b23n594k38 : Mid.Policy := ⟨594, 631, 38, 24, 15831, 86886, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b23n594k38_38 : Covers policyMangrove6b23n594k38 38 38 := by
  refine ⟨[(196617,2,0),
    (157305,3,0),
    (124940,4,0),
    (101875,4,0),
    (81758,4,0),
    (67440,4,0),
    (56829,4,0),
    (48522,4,0),
    (41646,4,0),
    (34749,4,0),
    (29068,4,0),
    (24195,4,0),
    (19031,4,0),
    (12218,4,0),
    (6661,3,0),
    (2817,2,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMangrove6b23n594k38 : Table policyMangrove6b23n594k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b23n594k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
