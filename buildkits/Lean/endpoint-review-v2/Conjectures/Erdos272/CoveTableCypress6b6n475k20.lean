module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 475 through 499 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b6n475k20 : Mid.Policy := ⟨475, 499, 20, 7, 14350, 89854, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b6n475k20_20 : Covers policyCypress6b6n475k20 20 20 := by
  refine ⟨[(4884,1,2),
    (0,2,9)],?_⟩
  decide +kernel

theorem tableCypress6b6n475k20 : Table policyCypress6b6n475k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b6n475k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
