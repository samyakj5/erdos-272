module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 647 through 660 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b11n647k25 : Mid.Policy := ⟨647, 660, 25, 12, 11996, 89231, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b11n647k25_25 : Covers policyMangrove6b11n647k25 25 25 := by
  refine ⟨[(103969,1,1),
    (56556,2,998),
    (33857,3,998),
    (19869,4,998),
    (11357,4,998),
    (0,3,0)],?_⟩
  decide +kernel

theorem tableMangrove6b11n647k25 : Table policyMangrove6b11n647k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b11n647k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
