module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 450 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress9b9n450k20 : Mid.Policy := ⟨450, 450, 20, 10, 14815, 95847, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress9b9n450k20_20 : Covers policyCypress9b9n450k20 20 20 := by
  refine ⟨[(90821,1,1),
    (57024,2,998),
    (47504,2,998),
    (37662,3,998),
    (32130,3,998),
    (28533,3,998),
    (25339,4,998),
    (22441,4,998),
    (19390,4,998),
    (17375,4,998),
    (16064,4,998),
    (14144,4,998),
    (11649,4,998),
    (8444,4,998),
    (1481,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableCypress9b9n450k20 : Table policyCypress9b9n450k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress9b9n450k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
