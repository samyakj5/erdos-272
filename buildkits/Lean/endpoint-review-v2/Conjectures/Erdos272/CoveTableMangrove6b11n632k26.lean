module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 660 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b11n632k26 : Mid.Policy := ⟨632, 660, 26, 12, 12470, 89416, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b11n632k26_26 : Covers policyMangrove6b11n632k26 26 26 := by
  refine ⟨[(109952,1,1),
    (62026,2,998),
    (39138,3,998),
    (26009,4,998),
    (18427,4,998),
    (12413,4,0),
    (2485,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableMangrove6b11n632k26 : Table policyMangrove6b11n632k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b11n632k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
