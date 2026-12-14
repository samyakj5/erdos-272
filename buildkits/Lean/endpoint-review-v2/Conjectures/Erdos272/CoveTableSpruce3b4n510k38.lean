module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 510 through 518 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce3b4n510k38 : Mid.Policy := ⟨510, 518, 38, 5, 18007, 71587, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce3b4n510k38_38 : Covers policySpruce3b4n510k38 38 38 := by
  refine ⟨[(6061,1,1),
    (0,2,998)],?_⟩
  decide +kernel

theorem tableSpruce3b4n510k38 : Table policySpruce3b4n510k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce3b4n510k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
