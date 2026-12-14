module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 39 to 39. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce3b4n500k39 : Mid.Policy := ⟨500, 574, 39, 5, 19392, 68484, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce3b4n500k39_39 : Covers policySpruce3b4n500k39 39 39 := by
  refine ⟨[(9516,1,1),
    (4041,2,998),
    (1264,3,998),
    (100,3,998),
    (0,3,998)],?_⟩
  decide +kernel

theorem tableSpruce3b4n500k39 : Table policySpruce3b4n500k39 39 39 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce3b4n500k39_39⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
