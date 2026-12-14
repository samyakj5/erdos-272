module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 570 through 574 with witness sizes from 45 to 45. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce3b4n570k45 : Mid.Policy := ⟨570, 574, 45, 5, 17417, 67969, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce3b4n570k45_45 : Covers policySpruce3b4n570k45 45 45 := by
  refine ⟨[(7821,1,1),
    (2172,2,998),
    (0,3,998)],?_⟩
  decide +kernel

theorem tableSpruce3b4n570k45 : Table policySpruce3b4n570k45 45 45 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce3b4n570k45_45⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
