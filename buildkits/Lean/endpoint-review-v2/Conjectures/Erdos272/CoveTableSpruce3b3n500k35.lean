module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 35 to 35. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce3b3n500k35 : Mid.Policy := ⟨500, 574, 35, 4, 18596, 75854, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce3b3n500k35_35 : Covers policySpruce3b3n500k35 35 35 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem tableSpruce3b3n500k35 : Table policySpruce3b3n500k35 35 35 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce3b3n500k35_35⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
