module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 28 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce5b6n500k28 : Mid.Policy := ⟨500, 574, 28, 7, 16721, 88944, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce5b6n500k28_28 : Covers policySpruce5b6n500k28 28 28 := by
  refine ⟨[(17056,1,2),
    (13394,2,6),
    (8035,2,9),
    (3715,2,14),
    (517,2,21),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableSpruce5b6n500k28 : Table policySpruce5b6n500k28 28 28 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce5b6n500k28_28⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
