module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 661 through 689 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b9n661k26 : Mid.Policy := ⟨661, 689, 26, 10, 11948, 88982, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b9n661k26_26 : Covers policyMangrove6b9n661k26 26 26 := by
  refine ⟨[(47176,1,2),
    (34253,2,4),
    (32350,2,4),
    (24438,2,6),
    (18970,3,6),
    (11166,3,9),
    (3325,3,14),
    (394,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b9n661k26 : Table policyMangrove6b9n661k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b9n661k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
