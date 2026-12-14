module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 532 through 574 with witness sizes from 42 to 42. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce3b4n532k42 : Mid.Policy := ⟨532, 574, 42, 5, 18367, 67616, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce3b4n532k42_42 : Covers policySpruce3b4n532k42 42 42 := by
  refine ⟨[(9302,1,1),
    (3830,2,998),
    (1158,3,998),
    (172,3,998),
    (0,3,998)],?_⟩
  decide +kernel

theorem tableSpruce3b4n532k42 : Table policySpruce3b4n532k42 42 42 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce3b4n532k42_42⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
