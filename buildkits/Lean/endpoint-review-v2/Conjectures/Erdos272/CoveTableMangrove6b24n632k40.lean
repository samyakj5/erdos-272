module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 40 to 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b24n632k40 : Mid.Policy := ⟨632, 689, 40, 25, 15314, 87364, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b24n632k40_40 : Covers policyMangrove6b24n632k40 40 40 := by
  refine ⟨[(193988,2,0),
    (153452,3,0),
    (119178,4,0),
    (93534,4,0),
    (73162,4,0),
    (58875,4,0),
    (47591,4,0),
    (38702,4,0),
    (30287,4,0),
    (23326,4,0),
    (15695,4,0),
    (9586,3,0),
    (1756,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableMangrove6b24n632k40 : Table policyMangrove6b24n632k40 40 40 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b24n632k40_40⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
