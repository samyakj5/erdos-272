module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress5b5n450k23 : Mid.Policy := ⟨450, 499, 23, 6, 16814, 88224, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress5b5n450k23_23 : Covers policyCypress5b5n450k23 23 23 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem tableCypress5b5n450k23 : Table policyCypress5b5n450k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress5b5n450k23_23⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
