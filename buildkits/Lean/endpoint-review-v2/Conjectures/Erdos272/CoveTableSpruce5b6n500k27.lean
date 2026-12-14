module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce5b6n500k27 : Mid.Policy := ⟨500, 574, 27, 7, 16609, 88824, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce5b6n500k27_27 : Covers policySpruce5b6n500k27 27 27 := by
  refine ⟨[(15176,1,2),
    (12018,2,6),
    (6437,2,9),
    (1881,2,14),
    (1286,1,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableSpruce5b6n500k27 : Table policySpruce5b6n500k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce5b6n500k27_27⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
