module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 34 to 34. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce3b6n500k34 : Mid.Policy := ⟨500, 574, 34, 7, 18294, 77707, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce3b6n500k34_34 : Covers policySpruce3b6n500k34 34 34 := by
  refine ⟨[(32293,1,1),
    (19458,2,998),
    (14773,2,998),
    (9289,3,998),
    (5347,4,998),
    (3145,4,998),
    (1861,4,998),
    (790,5,998),
    (55,5,998),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableSpruce3b6n500k34 : Table policySpruce3b6n500k34 34 34 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce3b6n500k34_34⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
