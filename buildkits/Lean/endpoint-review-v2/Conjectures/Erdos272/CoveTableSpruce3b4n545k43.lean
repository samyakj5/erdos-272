module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 545 through 574 with witness sizes from 43 to 43. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySpruce3b4n545k43 : Mid.Policy := ⟨545, 574, 43, 5, 18089, 67842, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSpruce3b4n545k43_43 : Covers policySpruce3b4n545k43 43 43 := by
  refine ⟨[(8672,1,1),
    (3159,2,998),
    (401,3,998),
    (0,3,998)],?_⟩
  decide +kernel

theorem tableSpruce3b4n545k43 : Table policySpruce3b4n545k43 43 43 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSpruce3b4n545k43_43⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
