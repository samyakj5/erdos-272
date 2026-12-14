module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 33 to 33. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress4b5n450k33 : Mid.Policy := ⟨450, 499, 33, 6, 19861, 74321, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress4b5n450k33_33 : Covers policyCypress4b5n450k33 33 33 := by
  refine ⟨[(21235,1,1),
    (11390,2,998),
    (6230,3,998),
    (3994,3,998),
    (1795,4,998),
    (611,4,998),
    (0,4,998)],?_⟩
  decide +kernel

theorem tableCypress4b5n450k33 : Table policyCypress4b5n450k33 33 33 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress4b5n450k33_33⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
