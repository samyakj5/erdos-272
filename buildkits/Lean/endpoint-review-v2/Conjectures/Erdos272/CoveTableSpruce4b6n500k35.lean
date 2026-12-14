module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 35 to 35. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce4b6n500k35 : Mid.Policy := ⟨500, 574, 35, 7, 18596, 78026, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce4b6n500k35_35 : Covers policySpruce4b6n500k35 35 35 := by
  refine ⟨[(31974,1,1),
    (18742,2,998),
    (10217,3,998),
    (6830,3,998),
    (3303,4,998),
    (1384,4,998),
    (1,5,998),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableSpruce4b6n500k35 : Table policySpruce4b6n500k35 35 35 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce4b6n500k35_35⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
