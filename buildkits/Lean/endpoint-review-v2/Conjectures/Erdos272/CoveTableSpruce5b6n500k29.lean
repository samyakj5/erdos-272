module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 29 to 29. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce5b6n500k29 : Mid.Policy := ⟨500, 574, 29, 7, 17089, 89067, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce5b6n500k29_29 : Covers policySpruce5b6n500k29 29 29 := by
  refine ⟨[(18933,1,2),
    (14804,2,6),
    (9665,2,9),
    (5500,2,14),
    (0,3,21)],?_⟩
  decide +kernel

theorem tableSpruce5b6n500k29 : Table policySpruce5b6n500k29 29 29 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce5b6n500k29_29⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
