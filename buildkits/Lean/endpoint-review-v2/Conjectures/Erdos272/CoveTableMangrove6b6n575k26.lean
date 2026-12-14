module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 603 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b6n575k26 : Mid.Policy := ⟨575, 603, 26, 7, 13722, 89402, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b6n575k26_26 : Covers policyMangrove6b6n575k26 26 26 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b6n575k26 : Table policyMangrove6b6n575k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b6n575k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
