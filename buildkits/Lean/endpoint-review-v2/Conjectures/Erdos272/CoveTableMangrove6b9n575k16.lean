module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b9n575k16 : Mid.Policy := ⟨575, 631, 16, 10, 10585, 88666, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b9n575k16_16 : Covers policyMangrove6b9n575k16 16 16 := by
  refine ⟨[(50466,1,1),
    (26747,2,998),
    (17898,2,998),
    (5772,3,998),
    (2836,2,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMangrove6b9n575k16 : Table policyMangrove6b9n575k16 16 16 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b9n575k16_16⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
