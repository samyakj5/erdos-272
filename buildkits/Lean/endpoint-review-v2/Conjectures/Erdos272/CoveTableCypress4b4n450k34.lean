module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 34 to 34. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress4b4n450k34 : Mid.Policy := ⟨450, 499, 34, 5, 19998, 72276, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress4b4n450k34_34 : Covers policyCypress4b4n450k34 34 34 := by
  refine ⟨[(7724,1,1),
    (1359,2,998),
    (0,2,998)],?_⟩
  decide +kernel

theorem tableCypress4b4n450k34 : Table policyCypress4b4n450k34 34 34 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress4b4n450k34_34⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
