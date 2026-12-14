module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b9n575k20 : Mid.Policy := ⟨575, 631, 20, 10, 12139, 88924, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b9n575k20_20 : Covers policyMangrove6b9n575k20 20 20 := by
  refine ⟨[(57164,1,2),
    (51532,2,4),
    (42165,2,6),
    (39740,2,6),
    (33959,2,9),
    (31705,2,9),
    (24577,3,21),
    (20743,3,14),
    (15318,3,32),
    (11686,3,21),
    (7031,3,32),
    (3471,3,32),
    (0,2,14)],?_⟩
  decide +kernel

theorem tableMangrove6b9n575k20 : Table policyMangrove6b9n575k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b9n575k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
