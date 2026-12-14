module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 557 through 574 with witness sizes from 44 to 44. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce3b4n557k44 : Mid.Policy := ⟨557, 574, 44, 5, 17702, 67950, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce3b4n557k44_44 : Covers policySpruce3b4n557k44 44 44 := by
  refine ⟨[(8208,1,1),
    (2529,2,998),
    (0,3,998)],?_⟩
  decide +kernel

theorem tableSpruce3b4n557k44 : Table policySpruce3b4n557k44 44 44 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce3b4n557k44_44⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
