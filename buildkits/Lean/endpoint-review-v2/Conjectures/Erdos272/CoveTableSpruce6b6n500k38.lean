module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 504 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce6b6n500k38 : Mid.Policy := ⟨500, 504, 38, 7, 18280, 76064, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce6b6n500k38_38 : Covers policySpruce6b6n500k38 38 38 := by
  refine ⟨[(33936,1,1),
    (19629,2,998),
    (10470,3,998),
    (5330,4,998),
    (3197,4,998),
    (1731,5,998),
    (866,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableSpruce6b6n500k38 : Table policySpruce6b6n500k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce6b6n500k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
