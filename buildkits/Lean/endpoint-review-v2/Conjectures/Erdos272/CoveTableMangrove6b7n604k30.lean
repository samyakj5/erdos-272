module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 604 through 631 with witness sizes from 30 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b7n604k30 : Mid.Policy := ⟨604, 631, 30, 8, 13932, 90072, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b7n604k30_30 : Covers policyMangrove6b7n604k30 30 30 := by
  refine ⟨[(19200,1,2),
    (15869,2,4),
    (8740,2,6),
    (2968,2,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b7n604k30 : Table policyMangrove6b7n604k30 30 30 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b7n604k30_30⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
