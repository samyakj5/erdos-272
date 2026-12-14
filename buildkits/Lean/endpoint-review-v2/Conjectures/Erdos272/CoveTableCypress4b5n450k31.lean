module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 31 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress4b5n450k31 : Mid.Policy := ⟨450, 499, 31, 6, 19312, 78426, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress4b5n450k31_31 : Covers policyCypress4b5n450k31 31 31 := by
  refine ⟨[(17130,1,1),
    (6546,2,998),
    (369,3,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableCypress4b5n450k31 : Table policyCypress4b5n450k31 31 31 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress4b5n450k31_31⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
