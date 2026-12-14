module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b9n575k15 : Mid.Policy := ⟨575, 631, 15, 10, 10330, 88608, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b9n575k15_15 : Covers policyMangrove6b9n575k15 15 15 := by
  refine ⟨[(48784,1,1),
    (26410,2,998),
    (17253,2,998),
    (5455,3,998),
    (1517,2,998),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableMangrove6b9n575k15 : Table policyMangrove6b9n575k15 15 15 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b9n575k15_15⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
