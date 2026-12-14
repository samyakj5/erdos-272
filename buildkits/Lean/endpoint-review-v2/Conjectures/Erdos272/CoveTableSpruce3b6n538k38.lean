module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 538 through 574 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce3b6n538k38 : Mid.Policy := ⟨538, 574, 38, 7, 17411, 75276, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce3b6n538k38_38 : Covers policySpruce3b6n538k38 38 38 := by
  refine ⟨[(31193,1,1),
    (18137,2,998),
    (9727,3,998),
    (4872,4,998),
    (2706,4,998),
    (1219,5,998),
    (417,5,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableSpruce3b6n538k38 : Table policySpruce3b6n538k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce3b6n538k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
