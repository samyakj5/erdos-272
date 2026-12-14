module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 10 to 10. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b6n575k10 : Mid.Policy := ⟨575, 631, 10, 7, 7507, 88368, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b6n575k10_10 : Covers policyMangrove6b6n575k10 10 10 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b6n575k10 : Table policyMangrove6b6n575k10 10 10 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b6n575k10_10⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
