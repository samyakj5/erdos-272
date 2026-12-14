module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 504 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce4b5n500k38 : Mid.Policy := ⟨500, 504, 38, 6, 18280, 72492, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce4b5n500k38_38 : Covers policySpruce4b5n500k38 38 38 := by
  refine ⟨[(19508,1,1),
    (9149,2,998),
    (4017,3,998),
    (874,4,998),
    (0,4,998)],?_⟩
  decide +kernel

theorem tableSpruce4b5n500k38 : Table policySpruce4b5n500k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce4b5n500k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
