module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 662 through 689 with witness sizes from 42 to 42. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b26n662k42 : Mid.Policy := ⟨662, 689, 42, 27, 14725, 87317, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b26n662k42_42 : Covers policyMangrove6b26n662k42 42 42 := by
  refine ⟨[(180151,2,0),
    (136544,3,0),
    (112433,3,0),
    (89461,3,0),
    (71786,3,0),
    (51681,4,0),
    (37292,4,0),
    (25029,4,0),
    (17870,3,0),
    (9388,3,0),
    (0,3,0)],?_⟩
  decide +kernel

theorem tableMangrove6b26n662k42 : Table policyMangrove6b26n662k42 42 42 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b26n662k42_42⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
