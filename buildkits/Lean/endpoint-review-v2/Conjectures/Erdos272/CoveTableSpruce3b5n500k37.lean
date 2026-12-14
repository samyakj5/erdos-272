module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 37 to 37. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce3b5n500k37 : Mid.Policy := ⟨500, 574, 37, 6, 18999, 72161, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce3b5n500k37_37 : Covers policySpruce3b5n500k37 37 37 := by
  refine ⟨[(19839,1,1),
    (10548,2,998),
    (5739,3,998),
    (3779,3,998),
    (1775,4,998),
    (808,4,998),
    (262,4,998),
    (44,4,998),
    (0,4,998)],?_⟩
  decide +kernel

theorem tableSpruce3b5n500k37 : Table policySpruce3b5n500k37 37 37 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce3b5n500k37_37⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
