module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 661 through 689 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b12n661k25 : Mid.Policy := ⟨661, 689, 25, 13, 11860, 88920, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b12n661k25_25 : Covers policyMangrove6b12n661k25 25 25 := by
  refine ⟨[(131958,1,1),
    (87565,2,1),
    (67767,2,998),
    (47446,3,998),
    (34851,4,998),
    (28517,4,998),
    (22914,5,998),
    (18736,5,998),
    (12956,4,0),
    (4497,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMangrove6b12n661k25 : Table policyMangrove6b12n661k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b12n661k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
