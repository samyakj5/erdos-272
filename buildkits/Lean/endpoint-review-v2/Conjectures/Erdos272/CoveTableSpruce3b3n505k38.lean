module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 505 through 509 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce3b3n505k38 : Mid.Policy := ⟨505, 509, 38, 4, 18142, 70526, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce3b3n505k38_38 : Covers policySpruce3b3n505k38 38 38 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem tableSpruce3b3n505k38 : Table policySpruce3b3n505k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce3b3n505k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
