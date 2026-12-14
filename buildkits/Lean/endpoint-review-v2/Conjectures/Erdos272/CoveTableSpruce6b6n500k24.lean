module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce6b6n500k24 : Mid.Policy := ⟨500, 574, 24, 7, 15615, 90169, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce6b6n500k24_24 : Covers policySpruce6b6n500k24 24 24 := by
  refine ⟨[(7831,1,2),
    (6072,2,6),
    (0,2,9)],?_⟩
  decide +kernel

theorem tableSpruce6b6n500k24 : Table policySpruce6b6n500k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce6b6n500k24_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
