module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 29 to 29. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b6n575k29 : Mid.Policy := ⟨575, 631, 29, 7, 14721, 89681, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b6n575k29_29 : Covers policyMangrove6b6n575k29 29 29 := by
  refine ⟨[(4233,1,2),
    (690,2,6),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b6n575k29 : Table policyMangrove6b6n575k29 29 29 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b6n575k29_29⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
