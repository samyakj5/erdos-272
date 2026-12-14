module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce6b6n500k23 : Mid.Policy := ⟨500, 574, 23, 7, 15379, 90051, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce6b6n500k23_23 : Covers policySpruce6b6n500k23 23 23 := by
  refine ⟨[(5949,1,2),
    (0,2,9)],?_⟩
  decide +kernel

theorem tableSpruce6b6n500k23 : Table policySpruce6b6n500k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce6b6n500k23_23⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
