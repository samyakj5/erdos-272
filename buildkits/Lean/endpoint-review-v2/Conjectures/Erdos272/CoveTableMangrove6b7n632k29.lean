module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 29 to 29. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b7n632k29 : Mid.Policy := ⟨632, 689, 29, 8, 13378, 89641, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b7n632k29_29 : Covers policyMangrove6b7n632k29 29 29 := by
  refine ⟨[(13209,1,2),
    (11412,2,4),
    (3968,2,6),
    (0,2,9)],?_⟩
  decide +kernel

theorem tableMangrove6b7n632k29 : Table policyMangrove6b7n632k29 29 29 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b7n632k29_29⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
