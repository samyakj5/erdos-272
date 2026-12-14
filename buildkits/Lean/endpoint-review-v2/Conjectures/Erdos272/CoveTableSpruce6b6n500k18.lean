module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce6b6n500k18 : Mid.Policy := ⟨500, 574, 18, 7, 13195, 89521, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce6b6n500k18_18 : Covers policySpruce6b6n500k18 18 18 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem tableSpruce6b6n500k18 : Table policySpruce6b6n500k18 18 18 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce6b6n500k18_18⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
