module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 457 through 462 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b8n457k19 : Mid.Policy := ⟨457, 462, 19, 9, 14346, 89553, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b8n457k19_19 : Covers policyCypress6b8n457k19 19 19 := by
  refine ⟨[(59245,1,1),
    (35342,2,998),
    (27987,2,998),
    (18803,3,998),
    (12388,3,998),
    (5723,3,998),
    (723,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableCypress6b8n457k19 : Table policyCypress6b8n457k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b8n457k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
