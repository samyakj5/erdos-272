module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 519 through 574 with witness sizes from 41 to 41. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce3b4n519k41 : Mid.Policy := ⟨519, 574, 41, 5, 18841, 67662, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce3b4n519k41_41 : Covers policySpruce3b4n519k41 41 41 := by
  refine ⟨[(9680,1,1),
    (4240,2,998),
    (1607,3,998),
    (14,4,998),
    (0,4,998)],?_⟩
  decide +kernel

theorem tableSpruce3b4n519k41 : Table policySpruce3b4n519k41 41 41 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce3b4n519k41_41⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
