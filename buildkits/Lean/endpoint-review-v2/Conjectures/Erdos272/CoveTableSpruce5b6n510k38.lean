module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 510 through 518 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce5b6n510k38 : Mid.Policy := ⟨510, 518, 38, 7, 18007, 75551, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce5b6n510k38_38 : Covers policySpruce5b6n510k38 38 38 := by
  refine ⟨[(33469,1,1),
    (19441,2,998),
    (10498,3,998),
    (5542,4,998),
    (3456,4,998),
    (1991,5,998),
    (1287,5,998),
    (858,2,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableSpruce5b6n510k38 : Table policySpruce5b6n510k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce5b6n510k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
