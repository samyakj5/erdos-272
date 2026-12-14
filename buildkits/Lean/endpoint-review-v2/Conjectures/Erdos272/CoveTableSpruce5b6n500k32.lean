module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 32 to 32. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce5b6n500k32 : Mid.Policy := ⟨500, 574, 32, 7, 17845, 85462, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce5b6n500k32_32 : Covers policySpruce5b6n500k32 32 32 := by
  refine ⟨[(24538,1,2),
    (19218,2,6),
    (14881,2,9),
    (11126,2,14),
    (5835,3,21),
    (2311,3,32),
    (0,4,32)],?_⟩
  decide +kernel

theorem tableSpruce5b6n500k32 : Table policySpruce5b6n500k32 32 32 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce5b6n500k32_32⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
