module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 32 to 32. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress4b5n450k32 : Mid.Policy := ⟨450, 499, 32, 6, 19500, 76371, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress4b5n450k32_32 : Covers policyCypress4b5n450k32 32 32 := by
  refine ⟨[(19185,1,1),
    (8926,2,998),
    (3319,3,998),
    (717,3,998),
    (0,3,998)],?_⟩
  decide +kernel

theorem tableCypress4b5n450k32 : Table policyCypress4b5n450k32 32 32 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress4b5n450k32_32⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
