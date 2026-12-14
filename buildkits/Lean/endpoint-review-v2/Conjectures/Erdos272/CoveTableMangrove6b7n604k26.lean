module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 604 through 631 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b7n604k26 : Mid.Policy := ⟨604, 631, 26, 8, 13076, 89739, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b7n604k26_26 : Covers policyMangrove6b7n604k26 26 26 := by
  refine ⟨[(12911,1,2),
    (5178,2,6),
    (0,2,9)],?_⟩
  decide +kernel

theorem tableMangrove6b7n604k26 : Table policyMangrove6b7n604k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b7n604k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
