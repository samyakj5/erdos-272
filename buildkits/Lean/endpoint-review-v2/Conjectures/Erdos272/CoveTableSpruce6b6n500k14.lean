module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce6b6n500k14 : Mid.Policy := ⟨500, 574, 14, 7, 11309, 89167, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce6b6n500k14_14 : Covers policySpruce6b6n500k14 14 14 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem tableSpruce6b6n500k14 : Table policySpruce6b6n500k14 14 14 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce6b6n500k14_14⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
