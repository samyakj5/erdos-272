module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress5b5n450k22 : Mid.Policy := ⟨450, 499, 22, 6, 16306, 88100, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress5b5n450k22_22 : Covers policyCypress5b5n450k22 22 22 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem tableCypress5b5n450k22 : Table policyCypress5b5n450k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress5b5n450k22_22⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
