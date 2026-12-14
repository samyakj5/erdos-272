module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 505 through 509 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce6b6n505k38 : Mid.Policy := ⟨505, 509, 38, 7, 18142, 76230, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce6b6n505k38_38 : Covers policySpruce6b6n505k38 38 38 := by
  refine ⟨[(33275,1,1),
    (19039,2,998),
    (9907,3,998),
    (4773,4,998),
    (2654,4,998),
    (1101,5,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableSpruce6b6n505k38 : Table policySpruce6b6n505k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce6b6n505k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
