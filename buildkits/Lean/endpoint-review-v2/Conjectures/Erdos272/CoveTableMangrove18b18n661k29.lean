module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 661 through 689 with witness sizes from 29 to 29. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove18b18n661k29 : Mid.Policy := ⟨661, 689, 29, 19, 12616, 100998, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove18b18n661k29_29 : Covers policyMangrove18b18n661k29 29 29 := by
  refine ⟨[(162885,3,1),
    (135845,4,1),
    (126350,5,1),
    (120558,5,0),
    (108098,5,0),
    (89465,5,0),
    (76908,4,0),
    (64682,4,0),
    (52437,4,0),
    (39530,4,0),
    (24487,4,0),
    (9150,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMangrove18b18n661k29 : Table policyMangrove18b18n661k29 29 29 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove18b18n661k29_29⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
