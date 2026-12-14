module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 475 through 499 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b6n475k19 : Mid.Policy := ⟨475, 499, 19, 7, 14040, 89737, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b6n475k19_19 : Covers policyCypress6b6n475k19 19 19 := by
  refine ⟨[(2895,1,2),
    (0,2,9)],?_⟩
  decide +kernel

theorem tableCypress6b6n475k19 : Table policyCypress6b6n475k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b6n475k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
