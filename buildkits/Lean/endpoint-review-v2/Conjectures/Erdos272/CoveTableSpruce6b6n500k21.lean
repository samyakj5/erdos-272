module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce6b6n500k21 : Mid.Policy := ⟨500, 574, 21, 7, 14706, 89827, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce6b6n500k21_21 : Covers policySpruce6b6n500k21 21 21 := by
  refine ⟨[(2173,1,2),
    (1266,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableSpruce6b6n500k21 : Table policySpruce6b6n500k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce6b6n500k21_21⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
