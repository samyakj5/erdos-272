module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 29 to 29. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress4b5n450k29 : Mid.Policy := ⟨450, 499, 29, 6, 18675, 82551, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress4b5n450k29_29 : Covers policyCypress4b5n450k29 29 29 := by
  refine ⟨[(13005,1,2),
    (10695,2,9),
    (7018,2,14),
    (3032,2,32),
    (307,3,32),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableCypress4b5n450k29 : Table policyCypress4b5n450k29 29 29 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress4b5n450k29_29⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
