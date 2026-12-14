module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress5b5n450k24 : Mid.Policy := ⟨450, 499, 24, 6, 17061, 88352, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress5b5n450k24_24 : Covers policyCypress5b5n450k24 24 24 := by
  refine ⟨[(538,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableCypress5b5n450k24 : Table policyCypress5b5n450k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress5b5n450k24_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
