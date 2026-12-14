module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 33 to 33. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce5b6n500k33 : Mid.Policy := ⟨500, 574, 33, 7, 18175, 83601, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce5b6n500k33_33 : Covers policySpruce5b6n500k33 33 33 := by
  refine ⟨[(26399,1,2),
    (20718,2,6),
    (16802,2,9),
    (13061,2,14),
    (7982,3,21),
    (4710,3,32),
    (2458,4,32),
    (1316,4,32),
    (0,2,32)],?_⟩
  decide +kernel

theorem tableSpruce5b6n500k33 : Table policySpruce5b6n500k33 33 33 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce5b6n500k33_33⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
