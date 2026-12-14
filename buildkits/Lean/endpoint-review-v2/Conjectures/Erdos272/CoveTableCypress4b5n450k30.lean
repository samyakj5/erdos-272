module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 30 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress4b5n450k30 : Mid.Policy := ⟨450, 499, 30, 6, 18846, 80486, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress4b5n450k30_30 : Covers policyCypress4b5n450k30 30 30 := by
  refine ⟨[(15070,1,1),
    (4122,2,998),
    (596,2,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableCypress4b5n450k30 : Table policyCypress4b5n450k30 30 30 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress4b5n450k30_30⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
