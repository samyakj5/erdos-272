module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b7n632k22 : Mid.Policy := ⟨632, 689, 22, 8, 11642, 89151, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b7n632k22_22 : Covers policyMangrove6b7n632k22 22 22 := by
  refine ⟨[(2623,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b7n632k22 : Table policyMangrove6b7n632k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b7n632k22_22⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
