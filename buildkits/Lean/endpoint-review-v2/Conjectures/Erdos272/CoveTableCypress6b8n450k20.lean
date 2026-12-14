module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 450 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b8n450k20 : Mid.Policy := ⟨450, 450, 20, 9, 14815, 90842, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b8n450k20_20 : Covers policyCypress6b8n450k20 20 20 := by
  refine ⟨[(62492,1,1),
    (37026,2,998),
    (29921,2,998),
    (20434,3,998),
    (14333,3,998),
    (9766,3,998),
    (1926,4,998),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableCypress6b8n450k20 : Table policyCypress6b8n450k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b8n450k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
