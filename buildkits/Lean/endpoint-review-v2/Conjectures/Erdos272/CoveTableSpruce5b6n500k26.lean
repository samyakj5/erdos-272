module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce5b6n500k26 : Mid.Policy := ⟨500, 574, 26, 7, 16226, 88709, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce5b6n500k26_26 : Covers policySpruce5b6n500k26 26 26 := by
  refine ⟨[(13291,1,2),
    (10726,2,6),
    (4913,2,9),
    (175,2,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableSpruce5b6n500k26 : Table policySpruce5b6n500k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce5b6n500k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
