module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 505 through 509 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce4b5n505k38 : Mid.Policy := ⟨505, 509, 38, 6, 18142, 72685, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce4b5n505k38_38 : Covers policySpruce4b5n505k38 38 38 := by
  refine ⟨[(18999,1,1),
    (8659,2,998),
    (3529,3,998),
    (335,4,998),
    (0,4,998)],?_⟩
  decide +kernel

theorem tableSpruce4b5n505k38 : Table policySpruce4b5n505k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce4b5n505k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
