module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 36 to 36. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce5b6n500k36 : Mid.Policy := ⟨500, 574, 36, 7, 18697, 78043, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce5b6n500k36_36 : Covers policySpruce5b6n500k36 36 36 := by
  refine ⟨[(31957,1,1),
    (18499,2,998),
    (13802,2,998),
    (8127,3,998),
    (3699,4,998),
    (1402,4,998),
    (269,4,998),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableSpruce5b6n500k36 : Table policySpruce5b6n500k36 36 36 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce5b6n500k36_36⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
