module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce6b6n500k20 : Mid.Policy := ⟨500, 574, 20, 7, 14134, 89721, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce6b6n500k20_20 : Covers policySpruce6b6n500k20 20 20 := by
  refine ⟨[(279,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableSpruce6b6n500k20 : Table policySpruce6b6n500k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce6b6n500k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
