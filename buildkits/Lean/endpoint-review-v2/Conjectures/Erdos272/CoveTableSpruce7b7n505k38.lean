module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 505 through 509 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce7b7n505k38 : Mid.Policy := ⟨505, 509, 38, 8, 18142, 77820, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce7b7n505k38_38 : Covers policySpruce7b7n505k38 38 38 := by
  refine ⟨[(53468,1,1),
    (31419,2,998),
    (22370,3,998),
    (14508,4,998),
    (11488,4,998),
    (9325,5,998),
    (8232,5,998),
    (7747,5,998),
    (7390,4,0),
    (6939,4,0),
    (6414,4,0),
    (5779,4,0),
    (5028,4,0),
    (4119,4,0),
    (3088,3,0),
    (1462,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableSpruce7b7n505k38 : Table policySpruce7b7n505k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce7b7n505k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
