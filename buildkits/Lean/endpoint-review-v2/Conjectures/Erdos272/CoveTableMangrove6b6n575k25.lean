module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 589 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b6n575k25 : Mid.Policy := ⟨575, 589, 25, 7, 13504, 89315, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b6n575k25_25 : Covers policyMangrove6b6n575k25 25 25 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b6n575k25 : Table policyMangrove6b6n575k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b6n575k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
