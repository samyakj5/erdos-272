module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 37 to 37. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b23n632k37 : Mid.Policy := ⟨632, 689, 37, 24, 14920, 90349, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b23n632k37_37 : Covers policyMangrove6b23n632k37 37 37 := by
  refine ⟨[(164552,3,0),
    (133318,4,0),
    (116160,4,0),
    (96662,4,0),
    (79331,4,0),
    (66303,4,0),
    (56203,4,0),
    (47107,4,0),
    (39804,4,0),
    (32346,4,0),
    (24928,4,0),
    (17964,4,0),
    (8416,4,0),
    (3349,2,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMangrove6b23n632k37 : Table policyMangrove6b23n632k37 37 37 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b23n632k37_37⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
