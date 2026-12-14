module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 504 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce7b7n500k38 : Mid.Policy := ⟨500, 504, 38, 8, 18280, 77663, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce7b7n500k38_38 : Covers policySpruce7b7n500k38 38 38 := by
  refine ⟨[(54337,1,1),
    (32184,2,998),
    (22993,3,998),
    (15082,4,998),
    (12137,4,998),
    (10017,5,998),
    (8993,5,998),
    (8506,5,998),
    (8347,4,0),
    (8162,4,0),
    (7957,4,0),
    (7738,4,0),
    (7495,4,0),
    (7168,4,0),
    (6786,4,0),
    (6346,4,0),
    (5817,4,0),
    (5195,4,0),
    (4435,4,0),
    (3703,3,0),
    (2559,3,0),
    (741,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableSpruce7b7n500k38 : Table policySpruce7b7n500k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce7b7n500k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
