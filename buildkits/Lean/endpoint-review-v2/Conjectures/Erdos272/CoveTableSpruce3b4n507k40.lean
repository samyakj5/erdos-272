module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 507 through 574 with witness sizes from 40 to 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce3b4n507k40 : Mid.Policy := ⟨507, 574, 40, 5, 19144, 67557, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce3b4n507k40_40 : Covers policySpruce3b4n507k40 40 40 := by
  refine ⟨[(10195,1,1),
    (4938,2,998),
    (2262,3,998),
    (763,4,998),
    (14,4,998),
    (0,4,998)],?_⟩
  decide +kernel

theorem tableSpruce3b4n507k40 : Table policySpruce3b4n507k40 40 40 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce3b4n507k40_40⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
