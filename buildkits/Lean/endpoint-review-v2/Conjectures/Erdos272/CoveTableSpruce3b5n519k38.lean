module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 519 through 537 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce3b5n519k38 : Mid.Policy := ⟨519, 537, 38, 6, 17833, 72967, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce3b5n519k38_38 : Covers policySpruce3b5n519k38 38 38 := by
  refine ⟨[(17862,1,1),
    (7767,2,998),
    (2671,3,998),
    (0,4,998)],?_⟩
  decide +kernel

theorem tableSpruce3b5n519k38 : Table policySpruce3b5n519k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce3b5n519k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
