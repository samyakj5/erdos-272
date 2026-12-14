module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 625 through 631 with witness sizes from 40 to 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b24n625k40 : Mid.Policy := ⟨625, 631, 40, 25, 15129, 86505, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b24n625k40_40 : Covers policyMangrove6b24n625k40 40 40 := by
  refine ⟨[(183553,2,0),
    (141174,3,0),
    (106141,4,0),
    (76643,4,0),
    (57434,4,0),
    (43642,4,0),
    (31836,4,0),
    (22784,4,0),
    (12919,4,0),
    (5199,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMangrove6b24n625k40 : Table policyMangrove6b24n625k40 40 40 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b24n625k40_40⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
