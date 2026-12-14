module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 457 through 462 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b8n457k20 : Mid.Policy := ⟨457, 462, 20, 9, 14662, 89653, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b8n457k20_20 : Covers policyCypress6b8n457k20 20 20 := by
  refine ⟨[(61333,1,1),
    (36523,2,998),
    (29407,2,998),
    (20153,3,998),
    (14132,3,998),
    (9583,3,998),
    (1732,4,998),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableCypress6b8n457k20 : Table policyCypress6b8n457k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b8n457k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
