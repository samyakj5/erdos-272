module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 36 to 36. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b22n632k36 : Mid.Policy := ⟨632, 689, 36, 23, 14682, 90252, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b22n632k36_36 : Covers policyMangrove6b22n632k36 36 36 := by
  refine ⟨[(168536,3,0),
    (138836,4,0),
    (122201,4,0),
    (105601,4,0),
    (87879,4,0),
    (74199,4,0),
    (63532,4,0),
    (54943,4,0),
    (46677,4,0),
    (39868,4,0),
    (32627,4,0),
    (25229,4,0),
    (18091,4,0),
    (11223,3,0),
    (1713,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableMangrove6b22n632k36 : Table policyMangrove6b22n632k36 36 36 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b22n632k36_36⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
