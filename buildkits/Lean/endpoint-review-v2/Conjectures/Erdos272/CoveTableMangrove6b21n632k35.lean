module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 35 to 35. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b21n632k35 : Mid.Policy := ⟨632, 689, 35, 22, 14605, 90156, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b21n632k35_35 : Covers policyMangrove6b21n632k35 35 35 := by
  refine ⟨[(173358,3,0),
    (145024,4,0),
    (123783,5,0),
    (104978,5,0),
    (89514,4,0),
    (77264,4,0),
    (67636,4,0),
    (59302,4,0),
    (50211,5,0),
    (43589,4,0),
    (37852,4,0),
    (31318,4,0),
    (24273,4,0),
    (17246,4,0),
    (10031,3,0),
    (0,3,0)],?_⟩
  decide +kernel

theorem tableMangrove6b21n632k35 : Table policyMangrove6b21n632k35 35 35 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b21n632k35_35⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
