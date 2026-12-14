module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 37 to 37. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce6b6n500k37 : Mid.Policy := ⟨500, 574, 37, 7, 18999, 77905, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce6b6n500k37_37 : Covers policySpruce6b6n500k37 37 37 := by
  refine ⟨[(32095,1,1),
    (18567,2,998),
    (9662,3,998),
    (4418,4,998),
    (1800,4,998),
    (0,5,998)],?_⟩
  decide +kernel

theorem tableSpruce6b6n500k37 : Table policySpruce6b6n500k37 37 37 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce6b6n500k37_37⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
