module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 34 to 34. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress5b5n450k34 : Mid.Policy := ⟨450, 499, 34, 6, 19998, 74344, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress5b5n450k34_34 : Covers policyCypress5b5n450k34 34 34 := by
  refine ⟨[(21212,1,1),
    (11047,2,998),
    (5835,3,998),
    (2533,4,998),
    (757,4,998),
    (0,4,998)],?_⟩
  decide +kernel

theorem tableCypress5b5n450k34 : Table policyCypress5b5n450k34 34 34 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress5b5n450k34_34⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
