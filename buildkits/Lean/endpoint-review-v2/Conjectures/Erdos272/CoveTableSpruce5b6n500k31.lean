module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 31 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce5b6n500k31 : Mid.Policy := ⟨500, 574, 31, 7, 17669, 87326, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce5b6n500k31_31 : Covers policySpruce5b6n500k31 31 31 := by
  refine ⟨[(22674,1,2),
    (17738,2,6),
    (13067,2,9),
    (9230,2,14),
    (3701,3,21),
    (0,3,32)],?_⟩
  decide +kernel

theorem tableSpruce5b6n500k31 : Table policySpruce5b6n500k31 31 31 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce5b6n500k31_31⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
