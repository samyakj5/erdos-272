module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 519 through 537 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce6b7n519k38 : Mid.Policy := ⟨519, 537, 38, 8, 17833, 78499, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce6b7n519k38_38 : Covers policySpruce6b7n519k38 38 38 := by
  refine ⟨[(50866,1,1),
    (29443,2,998),
    (19441,3,998),
    (12321,4,998),
    (9404,4,998),
    (7161,5,998),
    (6064,5,998),
    (5158,4,0),
    (4296,3,0),
    (3046,3,0),
    (1045,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableSpruce6b7n519k38 : Table policySpruce6b7n519k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce6b7n519k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
