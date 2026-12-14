module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 30 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce5b6n500k30 : Mid.Policy := ⟨500, 574, 30, 7, 17256, 89195, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce5b6n500k30_30 : Covers policySpruce5b6n500k30 30 30 := by
  refine ⟨[(20805,1,2),
    (16241,2,6),
    (11332,2,9),
    (7364,2,14),
    (1633,3,21),
    (0,2,21)],?_⟩
  decide +kernel

theorem tableSpruce5b6n500k30 : Table policySpruce5b6n500k30 30 30 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce5b6n500k30_30⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
