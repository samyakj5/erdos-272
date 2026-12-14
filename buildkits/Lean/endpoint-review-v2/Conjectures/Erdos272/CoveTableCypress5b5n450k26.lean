module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress5b5n450k26 : Mid.Policy := ⟨450, 499, 26, 6, 17732, 88622, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress5b5n450k26_26 : Covers policyCypress5b5n450k26 26 26 := by
  refine ⟨[(4712,1,2),
    (2399,2,9),
    (0,2,14)],?_⟩
  decide +kernel

theorem tableCypress5b5n450k26 : Table policyCypress5b5n450k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress5b5n450k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
