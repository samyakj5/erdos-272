module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 39 to 39. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce5b5n500k39 : Mid.Policy := ⟨500, 574, 39, 6, 19392, 72521, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce5b5n500k39_39 : Covers policySpruce5b5n500k39 39 39 := by
  refine ⟨[(19479,1,1),
    (9696,2,998),
    (4672,3,998),
    (1510,4,998),
    (49,4,998),
    (0,4,998)],?_⟩
  decide +kernel

theorem tableSpruce5b5n500k39 : Table policySpruce5b5n500k39 39 39 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce5b5n500k39_39⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
