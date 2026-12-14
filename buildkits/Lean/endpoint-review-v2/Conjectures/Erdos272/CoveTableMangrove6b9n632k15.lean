module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b9n632k15 : Mid.Policy := ⟨632, 689, 15, 10, 9365, 88784, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b9n632k15_15 : Covers policyMangrove6b9n632k15 15 15 := by
  refine ⟨[(36217,1,2),
    (29360,2,9),
    (25877,2,9),
    (20713,2,14),
    (17565,2,14),
    (12241,2,21),
    (8719,2,21),
    (4184,2,32),
    (856,2,32),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b9n632k15 : Table policyMangrove6b9n632k15 15 15 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b9n632k15_15⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
