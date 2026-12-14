module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 519 through 537 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce8b9n519k38 : Mid.Policy := ⟨519, 537, 38, 10, 17833, 81502, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce8b9n519k38_38 : Covers policySpruce8b9n519k38 38 38 := by
  refine ⟨[(101813,1,1),
    (62117,2,998),
    (45929,3,998),
    (35790,4,998),
    (31604,5,998),
    (30102,5,0),
    (28917,5,0),
    (27545,4,0),
    (25499,4,0),
    (22657,4,0),
    (19957,4,0),
    (17289,4,0),
    (14621,4,0),
    (11947,4,0),
    (8985,4,0),
    (5661,4,0),
    (2085,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableSpruce8b9n519k38 : Table policySpruce8b9n519k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce8b9n519k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
