module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 510 through 518 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce7b7n510k38 : Mid.Policy := ⟨510, 518, 38, 8, 18007, 78789, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce7b7n510k38_38 : Covers policySpruce7b7n510k38 38 38 := by
  refine ⟨[(51800,1,1),
    (29783,2,998),
    (19485,3,998),
    (12273,4,998),
    (9366,4,998),
    (7120,5,998),
    (5788,4,0),
    (4605,3,0),
    (2887,3,0),
    (207,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableSpruce7b7n510k38 : Table policySpruce7b7n510k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce7b7n510k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
