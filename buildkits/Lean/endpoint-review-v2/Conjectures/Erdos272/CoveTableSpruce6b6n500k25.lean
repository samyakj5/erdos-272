module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce6b6n500k25 : Mid.Policy := ⟨500, 574, 25, 7, 16113, 90291, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce6b6n500k25_25 : Covers policySpruce6b6n500k25 25 25 := by
  refine ⟨[(9709,1,2),
    (7285,2,6),
    (1290,2,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableSpruce6b6n500k25 : Table policySpruce6b6n500k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce6b6n500k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
