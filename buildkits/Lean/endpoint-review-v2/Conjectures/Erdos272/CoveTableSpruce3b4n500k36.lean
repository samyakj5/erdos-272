module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 36 to 36. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce3b4n500k36 : Mid.Policy := ⟨500, 574, 36, 5, 18697, 74005, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce3b4n500k36_36 : Covers policySpruce3b4n500k36 36 36 := by
  refine ⟨[(3995,1,2),
    (1086,2,21),
    (0,2,32)],?_⟩
  decide +kernel

theorem tableSpruce3b4n500k36 : Table policySpruce3b4n500k36 36 36 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce3b4n500k36_36⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
