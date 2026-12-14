module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce6b6n500k22 : Mid.Policy := ⟨500, 574, 22, 7, 14918, 89937, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce6b6n500k22_22 : Covers policySpruce6b6n500k22 22 22 := by
  refine ⟨[(4063,1,2),
    (0,2,9)],?_⟩
  decide +kernel

theorem tableSpruce6b6n500k22 : Table policySpruce6b6n500k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce6b6n500k22_22⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
